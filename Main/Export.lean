import Epoch.Check.Export

/-- `lake exe export-circuit`. -/
def main (args : List String) : IO UInt32 := Check.Export.main args
