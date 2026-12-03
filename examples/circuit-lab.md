# آزمایش مدار، کنترل و طراحی

## مدار RC و مدل خارجی

```spice
{
  "title": "شماتیک فیلتر RC",
  "netlist": "V1 in 0 1\nX1 in out lowpass r=1k\nB1 scaled 0 V=2*V(out)\n.lib filter.lib typical\n.tran 10u 5m uic\n.save v(out) v(scaled)",
  "files": {"filter.lib": ".lib typical\n.subckt lowpass a b params: r=2k\nR1 a b {r}\nC1 b 0 1u IC=0\n.ends lowpass\n.endl typical"}
}
```

```spice-sim
{
  "netlist": "V1 in 0 1\nX1 in out lowpass r=1k\nB1 scaled 0 V=2*V(out)\n.lib filter.lib typical\n.tran 10u 5m uic",
  "files": {"filter.lib": ".lib typical\n.subckt lowpass a b params: r=2k\nR1 a b {r}\nC1 b 0 1u IC=0\n.ends lowpass\n.endl typical"},
  "traces": ["v(out)", "v(scaled)"]
}
```

## زمان‌بندی دیجیتال

```logic-sim
IN DATA[3:0], CLK
P = AND(DATA[3], DATA[1])
Q = DFF(P, CLK)
OUT Q
AT 0 DATA=0b1010, CLK=0
AT 10 CLK=1
DELAY P=3
DELAY Q=2
RUN 20
WATCH DATA, DATA[3], P, CLK, Q
```

## اجرای PLC

```ladder-sim
L1 -- NC(Stop) -- [NO(Start) // NO(Motor)] -- COIL(Motor) -- N
L1 -- NO(Motor) -- TON(T1, 20) -- N
L1 -- NO(T1) -- COIL(Q) -- N
SCAN 10
RUN 70
AT 5 Start=1
AT 15 Start=0
AT 45 Stop=1
WATCH Motor,T1,Q
```

## برد دو لایه

```pcb
{
  "title": "برد آزمایشی دو لایه",
  "board": {"width": 20, "height": 14, "grid": 0.5},
  "pads": [
    {"id": "A", "at": [2, 7], "layer": "F.Cu"},
    {"id": "B", "at": [18, 7], "layer": "B.Cu"},
    {"id": "C", "at": [10, 2], "layer": "F.Cu"},
    {"id": "D", "at": [10, 12], "layer": "F.Cu"}
  ],
  "nets": {"SIGNAL": ["A", "B"], "GND": ["C", "D"]}
}
```

## لوله‌کشی و ابزار دقیق

```pid
title: خط انتقال آب
equipment TK1 tank at (0,0) : خوراک
equipment P1 pump at (1,0) : پمپ
equipment FV1 control-valve at (2,0)
equipment HX1 exchanger at (3,0)
instrument FT1 FT-101 at (2,1.3)
pipe TK1.out -> P1.in : آب
pipe P1.out -> FV1.in
pipe FV1.out -> HX1.in
signal FT1.bottom -- FV1.top
```

## طرح TikZ با متن فارسی

```tikz-latex
\begin{tikzpicture}
\foreach \i in {0,1,2} {
  \fill[blue] (\i,0) circle (0.08);
}
\node at (1,1) {\RL{میلی‌ثانیه \lr{RC (50 Hz)}}};
\end{tikzpicture}
```

## پنل ترکیبی

```composite
layout: row
--- panel tag=logic caption="گیت معکوس‌کننده" ---
IN A
Y = NOT(A)
OUT Y
--- panel tag=ladder caption="کنتاکت توقف و سیم‌پیچ" ---
L1 -- NC(توقف) -- COIL(راه‌انداز) -- N
```
