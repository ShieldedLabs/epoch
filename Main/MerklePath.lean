import Epoch.Check.MerklePath

/-- `lake exe check-merkle-path`. -/
def main (args : List String) : IO UInt32 := Check.MerklePath.main args
