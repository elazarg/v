from client import _render


def render_derived_count(inputs: dict) -> str:
    """Development variant that supplies the effective selector count from Python."""
    count = min(inputs["k"], len(inputs["weights"]) // 2)
    return _render(inputs, count)
