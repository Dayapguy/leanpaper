module

public import Lib.Mod

public theorem Lib.viaModuleGap (n : Nat) : n < n + 2 := by exact Lib.modGap n
public theorem Lib.viaModule (n : Nat) : n < n + 2 := by exact Lib.modFine n
