import Epoch.Check.Transaction

/-- `lake exe check-transaction-without-spend-authority`. -/
def main (args : List String) : IO UInt32 := Check.Transaction.main args
