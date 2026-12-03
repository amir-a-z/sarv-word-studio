"""Orthogonal routing around rectangular obstacles in schematics."""

from bisect import bisect_left
from functools import lru_cache
import heapq
from typing import Sequence


Point = tuple[float, float]
Rect = tuple[float, float, float, float]


def crosses_rect(a: Point, b: Point, rect: Rect) -> bool:
    """An axis-aligned segment crosses the open interior of a rectangle."""
    x0, y0, x1, y1 = rect
    xlo, xhi = sorted((a[0], b[0]))
    ylo, yhi = sorted((a[1], b[1]))
    return xlo < x1 and xhi > x0 and ylo < y1 and yhi > y0


def inside(p: Point, rect: Rect) -> bool:
    return rect[0] < p[0] < rect[2] and rect[1] < p[1] < rect[3]


def simplify(points: Sequence[Point]) -> list[Point]:
    result: list[Point] = []
    for p in points:
        if result and p == result[-1]:
            continue
        if len(result) > 1:
            a, b = result[-2:]
            if any(a[i] == b[i] == p[i] for i in range(2)):
                result[-1] = p
                continue
        result.append(p)
    return result


def orthogonal_route(start: Point, end: Point, boxes: Sequence[Rect], *,
                     clearance: float = 6.0, bend_cost: float = 14.0, budget: int = 18_000) -> list[Point] | None:
    """Find a short axis-aligned route on the visibility grid of obstacle edges."""
    if start == end:
        return [start]
    obstacles = [(a - clearance, b - clearance, c + clearance, d + clearance) for a, b, c, d in boxes]
    if any(inside(start, r) or inside(end, r) for r in obstacles):
        return None

    for elbow in ((end[0], start[1]), (start[0], end[1])):
        if not any(crosses_rect(start, elbow, r) or crosses_rect(elbow, end, r) for r in obstacles):
            return simplify([start, elbow, end])

    xs = sorted({start[0], end[0], *(x for r in obstacles for x in (r[0], r[2]))})
    ys = sorted({start[1], end[1], *(y for r in obstacles for y in (r[1], r[3]))})
    first = bisect_left(xs, start[0]), bisect_left(ys, start[1]), 0
    target = bisect_left(xs, end[0]), bisect_left(ys, end[1])

    @lru_cache(maxsize=None)
    def intervals(direction: int, index: int) -> tuple[tuple[float, float], ...]:
        coord = ys[index] if direction == 1 else xs[index]
        other = direction % 2
        ranges = sorted((r[1 - other], r[3 - other]) for r in obstacles if r[other] < coord < r[other + 2])
        result: list[tuple[float, float]] = []
        for lo, hi in ranges:
            if result and lo < result[-1][1]:
                result[-1] = (result[-1][0], max(result[-1][1], hi))
            else:
                result.append((lo, hi))
        return tuple(result)

    def distance(x: int, y: int) -> float:
        return abs(xs[x] - end[0]) + abs(ys[y] - end[1])

    costs = {first: 0.0}
    parents = {first: None}
    heap = [(distance(*first[:2]), 0.0, first)]
    while heap and budget:
        _, used, state = heapq.heappop(heap)
        if used != costs.get(state):
            continue
        budget -= 1
        x, y, previous = state
        if (x, y) == target:
            route = []
            while state is not None:
                route.append((xs[state[0]], ys[state[1]]))
                state = parents[state]
            return simplify(route[::-1])
        for nx, ny, axis in ((x - 1, y, 1), (x + 1, y, 1), (x, y - 1, 2), (x, y + 1, 2)):
            if not (0 <= nx < len(xs) and 0 <= ny < len(ys)):
                continue
            if axis == 1:
                orig, dest, index = xs[x], xs[nx], y
            else:
                orig, dest, index = ys[y], ys[ny], x
            lo, hi = sorted((orig, dest))
            ranges = intervals(axis, index)
            index = bisect_left(ranges, (hi,))
            if index and ranges[index - 1][1] > lo:
                continue
            cost = used + hi - lo + (bend_cost if previous not in {0, axis} else 0)
            nxt = nx, ny, axis
            if cost < costs.get(nxt, float("inf")):
                costs[nxt] = cost
                parents[nxt] = state
                heapq.heappush(heap, (cost + distance(nx, ny), cost, nxt))
    return None
