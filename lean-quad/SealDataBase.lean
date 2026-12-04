import Init.Data.Rat

namespace UpperSealData
abbrev Point := Rat × Rat

def normals : List Point := [((-394797 / 401525), (-73196 / 401525)), (0, -1), ((8280063705495357153 / 12200000000154183905), (8959941129086763296 / 12200000000154183905)), ((441750161615997312393 / 1126250000000006852105), (1035999931086993696976 / 1126250000000006852105))]

/-- Both rays test this same canonical guard at each placement occurrence. -/
def guardOffsets : Point := (26136363654097 / 50000000000000, 22255351628849 / 50000000000000)

def nodeOffsets (_ : Nat) : Point := guardOffsets

/-- Slot zero is unused by escape rows, and all other slots select the common guard. -/
def nodePolicy : Array Nat := Array.replicate 21869 0
end UpperSealData
