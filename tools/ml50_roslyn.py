"""Build isolated SDK-local Roslyn hosts without restoring external packages."""
import os
import shutil
from ml50_native_process import run


def build(tmp, adapter):
    os.environ.update(DOTNET_NOLOGO="1", DOTNET_CLI_TELEMETRY_OPTOUT="1",
                      DOTNET_CLI_UI_LANGUAGE="en-US", DOTNET_ROLL_FORWARD="Disable")
    for name in ("Runner.csproj", "Program.cs"):
        shutil.copy(adapter + name, tmp)
    (tmp / "global.json").write_text('{"sdk":{"version":"8.0.424","rollForward":"disable"}}')
    (tmp / "NuGet.Config").write_text("<configuration><packageSources><clear/></packageSources></configuration>")
    if run(["dotnet", "--version"], cwd=tmp).strip() != "8.0.424":
        raise RuntimeError("unexpected Roslyn SDK")
    run(["dotnet", "build", "Runner.csproj", "--nologo", "-o", "out",
         "-p:UseSharedCompilation=false"], cwd=tmp)
    return ["dotnet", "--fx-version", "8.0.30", str(tmp / "out/Runner.dll")]
