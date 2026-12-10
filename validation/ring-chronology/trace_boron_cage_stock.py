"""Read the two scored Rule 4b lists at the actual stock Centres bond comparison."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

import pexpect


JAR = "99fd24cfbb73a138942cf30012980d2174b5a185c61739550a118b16ba1f03bd"
ROW = "d0d89a6fb767ca9bbd66f831f29c8707207f8f58a4dc99001d6e4c4feb590d04"


def trace(args):
    assert sha256(args.jar.read_bytes()).hexdigest() == JAR
    row, = (line for line in args.frames.read_bytes().splitlines(keepends=True)
            if line.startswith(b"00-01-True-False\t"))
    assert sha256(row).hexdigest() == ROW
    classpath = os.pathsep.join(map(str, (args.jar.resolve(), args.classes.resolve())))
    with subprocess.Popen(
        [args.java, "-agentlib:jdwp=transport=dt_socket,server=y,suspend=y,address=127.0.0.1:0",
         "-cp", classpath, "MixedRingOrderOracle"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    ) as target:
        try:
            address = target.stdout.readline().decode().strip()
            port = re.fullmatch(r"Listening for transport dt_socket at address: (\d+)", address)
            assert port, address
            target.stdin.write(row)
            target.stdin.close()
            with pexpect.spawn(args.jdb, ["-attach", port[1]], encoding="utf-8",
                               timeout=30, echo=False) as debugger:
                def prompt():
                    debugger.expect(r"(?:main\[\d+\]|>) ")
                    return debugger.before.replace("\r", "").strip()

                def command(line):
                    debugger.sendline(line)
                    return prompt()

                prompt()
                rule = "com.simolecule.centres.rules.Rule4b"
                command(f"stop at {rule}:378")
                debugger.sendline("cont")
                debugger.expect(r"Breakpoint hit:")
                hit = prompt()
                print(hit)
                assert "Rule4b.compare()" in hit and "line=378" in hit
                expected = {
                    "a.beg.atom": "3", "a.end.atom": "4", "b.end.atom": "17", "cmp": "-1",
                    "list1.get(0).descriptors": "[R, R, S, R, S, R, S, R, S]",
                    "list1.get(1).descriptors": "[S, S, R, S, R, S, R, S, R]",
                    "list2.get(0).descriptors": "[R, R, R, S, S, S, S, R, R]",
                    "list2.get(1).descriptors": "[S, S, S, R, R, R, R, S, S]",
                }
                for expression, value in expected.items():
                    result = command("print " + expression)
                    print(result)
                    assert result.split(" = ")[-1].strip('"') == value
                stack = command("where")
                print(stack)
                assert "com.simolecule.centres.config.Sp2Bond.label " in stack
                debugger.sendline("cont")
                debugger.expect(r"The application exited")
            assert target.wait(timeout=15) == 0
            output = target.stdout.read().decode().strip()
            assert output == "Stock Centres 1.0 matched 1 supplied focus readings.", output
            print(output)
        finally:
            if target.poll() is None:
                target.kill()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("jar", type=Path)
    parser.add_argument("classes", type=Path, help="Compiled unmodified MixedRingOrderOracle")
    parser.add_argument("frames", type=Path, help="Stock-input TSV from the boron cage replay")
    parser.add_argument("--java", default="java")
    parser.add_argument("--jdb", default="jdb", help="JDK command-line Java debugger")
    trace(parser.parse_args())
