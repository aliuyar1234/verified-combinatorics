"""Reproduce the complete C++ pattern log for one high path rung."""
import argparse
from pathlib import Path
import subprocess


def discover(binary, k, destination):
    # Warm runs supply verified templates to the depth-first extension search.
    # A line limit selects the reproducible prefix used in the original run.
    warm_settings = {
        11: (8, 75000, [], None),
        12: (7, 50000, ["guided"], None),
        13: (7, 50000, ["guided"], 3000),
        14: (6, 30000, [], 3000),
    }
    destination = Path(destination)
    base = [binary, str(k)]
    if k in warm_settings:
        depth, budget, mode, limit = warm_settings[k]
        seed = destination.with_suffix(".seed")
        with seed.open("wb") as out:
            cmd = [*base,str(depth),str(budget),*mode]
            if limit is None:
                result = subprocess.run(cmd, stdout=out)
                if result.returncode not in (0,1):
                    raise RuntimeError(f"warm search failed with status {result.returncode}")
            else:
                with subprocess.Popen(cmd,stdout=subprocess.PIPE) as child:
                    for _ in range(limit):
                        line = child.stdout.readline()
                        if not line.endswith(b"\n"):
                            raise RuntimeError("warm search ended before the requested prefix")
                        out.write(line)
                    child.stdout.close()
        budget = {11:900000,12:900000,13:350000,14:400000}[k]
        mode = "full-ascending" if k<=12 else "full"
        args = ["0",str(budget),mode,str(seed)]
    elif k == 17:
        # A deterministic prefix supplies initial patterns. Closing masks 3
        # and 9 in the second pair pass can make mask 129 cheap in the third.
        seed = destination.with_suffix(".seed0")
        with seed.open("wb") as out, subprocess.Popen(
                [*base,"0","90000","full"], stdout=subprocess.PIPE) as child:
            for _ in range(48946):
                line = child.stdout.readline()
                if not line.endswith(b"\n"):
                    raise RuntimeError("17-vertex warm search ended before its seed prefix")
                out.write(line)
            child.stdout.close()
            child.terminate()
        for stage, budget in enumerate((4000,100000), start=1):
            target = destination.with_suffix(f".seed{stage}")
            with target.open("wb") as out:
                result = subprocess.run([*base,"0",str(budget),"pair-path",str(seed)],stdout=out)
            if result.returncode == 0:
                target.replace(destination)
                return
            if result.returncode != 1:
                raise RuntimeError(f"pair search failed with status {result.returncode}")
            seed = target
        args = ["0","10000","pair-path",str(seed)]
    elif k in (15,16):
        seed = None
        for stage, budget in enumerate((400000, 1200000, 2400000), start=1):
            target = destination.with_suffix(f".seed{stage}")
            cmd = [*base, "0", str(budget), "full"]
            if seed is not None:
                cmd.append(str(seed))
            with target.open("wb") as out:
                result = subprocess.run(cmd, stdout=out)
            if result.returncode == 0:
                target.replace(destination)
                return
            if result.returncode != 1:
                raise RuntimeError(f"single-neighbor search failed with status {result.returncode}")
            seed = target
        args = ["0", str({15:3000000,16:1000000}[k]), "pair" if k==15 else "pair-path", str(seed)]
    elif k in (9,10):
        args = ["8","75000"]
    else:
        args = ["0","400000","full"]
    pending = destination.with_suffix(".partial")
    with pending.open("wb") as out:
        subprocess.run([*base,*args],stdout=out,check=True)
    pending.replace(destination)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("binary")
    parser.add_argument("k",type=int,choices=range(9,18))
    parser.add_argument("output")
    args=parser.parse_args()
    discover(args.binary,args.k,args.output)
