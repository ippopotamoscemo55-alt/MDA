"""Confronto fra l'esperimento iniziale e le regole del laboratorio v2."""
from collections import Counter


def close(premises, rules):
    reached = set(premises)
    while True:
        before = len(reached)
        for source, target, _ in rules:
            if reached.issuperset(source):
                reached.add(target)
        if len(reached) == before:
            return reached


def audit(base, rules, added, profiles, catalog):
    old = [rule for rule in rules if rule not in added]
    cases = []
    summary = Counter()
    groups = set()
    for mask in range(1 << len(base)):
        selected = tuple(k for i, k in enumerate(base) if mask & (1 << i))
        previous = close(selected, old)
        current = close(selected, rules)
        for target in base:
            finite_hit = any(set(selected) <= p and target not in p for p in profiles)
            examples = [k for k, p in catalog.items() if set(selected) <= p and target not in p]
            tag = ("conflict" if target in current and (finite_hit or examples) else
                   "deduced" if target in current else "finite" if finite_hit else
                   "catalog" if examples else "pending")
            summary[tag] += 1
            if target not in previous and not finite_hit and not set(examples) - {"interval"}:
                key = tuple(k for k in base if k in previous)
                groups.add((key, target))
                cases.append(dict(premises=selected, target=target, closure=key,
                                  status=tag, examples=examples))
    return dict(totals=dict(summary), prior_groups=len(groups), prior_pending=cases)
