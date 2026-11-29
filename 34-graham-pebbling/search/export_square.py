"""Regenerate the all-root Lean certificates from their exact integer inputs."""

import argparse
import gzip
import json
from pathlib import Path

from export_fiber import generate as fiber
from export_root import generate as boxes


def export(output):
    certs = Path(__file__).resolve().parent / "certificates"
    orbit_dir = output / "Orbits"
    orbit_dir.mkdir(parents=True, exist_ok=True)
    with gzip.open(certs / "lean_orbits.json.gz", "rt") as f:
        for data in json.load(f):
            boxes(data, orbit_dir / f"Root{data['root']}.lean")
    for source in sorted((certs / "lean_fibers").glob("root*.json.gz")):
        with gzip.open(source, "rt") as f:
            fiber(json.load(f), output / "Fibers")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "output",
        type=Path,
        nargs="?",
        default=Path(__file__).resolve().parents[1] / "lean" / "GrahamPebbling",
    )
    export(parser.parse_args().output)
