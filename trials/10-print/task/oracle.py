"""Reference model for print queue admission schedules."""

WORD_MASK = (1 << 32) - 1


def solve(case):
    backlog, incoming, permits = (list(words) for words in case["arrays"])
    capacities = list(case["capacities"])
    free = case["free"]
    exits = []

    for buffer_limit, payload_limit in case["calls"]:
        append_count = min(len(incoming), max(0, buffer_limit - len(backlog)))
        required_length = len(backlog) + append_count
        if required_length > capacities[0]:
            if required_length > free:
                exits.append("NoSpace")
                continue
            free -= required_length - capacities[0]
            capacities[0] = required_length

        backlog.extend(incoming[:append_count])
        first_zero = next((i + 1 for i, word in enumerate(backlog) if word == 0), 0)
        position = first_zero & WORD_MASK
        del incoming[:append_count]

        if position == 0:
            exits.append("Buffered")
        elif position == 1:
            del backlog[0]
            exits.append("Heartbeat")
        elif position - 2 > payload_limit:
            exits.append("Paused")
        else:
            queue_id = backlog[0]
            del backlog[:position]
            if queue_id in permits:
                permits[permits.index(queue_id)] = 0
                exits.append("Accepted")
            else:
                exits.append("NoPermit")

    return {"arrays": [backlog, incoming, permits], "capacities": capacities, "exits": exits}
