import Epoch.Check.VKFile

/-- `lake exe check-vk`. -/
def main (args : List String) : IO UInt32 := Check.VKFile.main args
