import Epoch.Check.Chains

/-- `lake exe check-chains`. -/
def main (args : List String) : IO UInt32 := Check.Chains.main args
