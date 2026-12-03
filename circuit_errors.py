"""Errors shared by the circuit renderer and its input formats."""


class CircuitError(RuntimeError):
    """Invalid circuit input or a failed circuit operation."""


class SecurityError(CircuitError):
    """A circuit input requests access outside its document."""


class RasterizationError(CircuitError):
    """A circuit graphic could not be converted to an image."""
