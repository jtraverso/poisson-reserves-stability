import Std
namespace ResidualHall.Extension
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

-- Index i is j-2, and h is a+2-j. Keep products as pairs to avoid GCD work.
def pn (a : Nat) : Nat → Nat
  | 0 => 4*(a+1)^2-(2*a-1)
  | i+1 => pn a i * (2*(a-1-i))
def pd (a : Nat) : Nat → Nat
  | 0 => 4*(a+1)^2
  | i+1 => pd a i * (2*a-2-i)
def tn (a h : Nat) := (a+1)^h
def td (a : Nat) : Nat → Nat
  | 0 => 1
  | h+1 => td a h * (a+2+h)

def test (a i : Nat) :=
  decide (pn a i * td a (a-i) + tn a (a-i) * pd a i ≤ pd a i * td a (a-i))

theorem small_table : (List.range 118).all (fun b =>
    (List.range (b+10)).all (test (b+10))) = true := by
  decide +kernel

end ResidualHall.Extension
