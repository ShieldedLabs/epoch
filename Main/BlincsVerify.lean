import Epoch.Check.BlincsVerify

/-- `lake exe check-blincs-verify`. -/
def main (args : List String) : IO UInt32 := Check.BlincsVerify.main args
