import Epoch.Check.ValueBalance

/-- `lake exe check-value-balance`. -/
def main (args : List String) : IO UInt32 := Check.ValueBalance.main args
