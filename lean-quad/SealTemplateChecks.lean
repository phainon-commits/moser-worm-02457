import SealDataBase

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace UpperSealData

def dot (p q : Point) : Rat := p.1*q.1 + p.2*q.2
def cross (p q : Point) : Rat := p.1*q.2 - p.2*q.1
def add (p q : Point) : Point := (p.1+q.1,p.2+q.2)
def smul (a : Rat) (p : Point) : Point := (a*p.1,a*p.2)

end UpperSealData
