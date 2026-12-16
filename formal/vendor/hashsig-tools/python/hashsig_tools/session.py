"""A persistent line-oriented native runner."""

import json
import subprocess


class RunnerSession:
    def __init__(self, binary, *args):
        self.args = args
        self.binary = binary

    def __enter__(self):
        self.process = subprocess.Popen(
            [self.binary, *self.args], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            text=True, encoding="utf-8",
        )
        return self

    def __exit__(self, exc_type, exc, traceback):
        self.process.stdin.close()
        self.process.stdout.close()
        status = self.process.wait()
        if status and exc_type is None:
            raise RuntimeError(f"{self.binary} exited with status {status}")

    def request(self, request):
        self.process.stdin.write(json.dumps(request) + "\n")
        self.process.stdin.flush()
        line = self.process.stdout.readline()
        if not line:
            raise RuntimeError(f"{self.binary} closed its response stream")
        response = json.loads(line)
        if "ok" not in response:
            raise RuntimeError(f"{self.binary}: {response}")
        return response["ok"]
