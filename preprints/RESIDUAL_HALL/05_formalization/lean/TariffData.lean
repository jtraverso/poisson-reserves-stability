import RatioTable

namespace ResidualHall.Tariff
open CycleArithmetic CycleBonus
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def count (n : Nat) := n * CycleBonus.mu
def drop (n j : Nat) : Rat := ((List.range j).map fun i => ((n-i : Nat) : Rat)).prod
def common (n j : Nat) : Rat := (count n)^j *
  ((List.range j).map fun i : Nat => (1-(i:Rat)*(CycleBonus.C/n))).prod
def conv : Nat → Nat → Rat
  | 0, j => if j=0 then 1 else 0
  | 1, j => if j≤48 then value j else 0
  | m+2, j => ((List.range 49).map fun a =>
       if a≤j then value a * conv (m+1) (j-a) else 0).sum
def exactCap (m j : Nat) : Rat := (fac j:Rat) * conv m j

def test (n L a i : Nat) (B : Nat → Rat) (budget : Rat) (wins : Bool) : Bool :=
  let v := B i / drop L i
  let y := count n - a - ((L:Rat)-a)*v
  let x := 1-v-y
  decide (0 ≤ v ∧ 0 ≤ x ∧ 0 ≤ y ∧ B i = v * drop L i ∧
    (if wins then v < budget else budget < v)) &&
  (List.range (L+1)).all (fun j => decide (2 ≤ j →
    x*drop a j + y*drop (a+1) j + v*drop L j ≤ B j))

def both (m L a i : Nat) (budget : Rat) (wins : Bool) :=
  test (48*m) L a i (common (48*m)) budget wins &&
  test (48*m) L a i (exactCap m) budget wins

theorem single_good : both 1 24 10 18 (1/5000) true = true := by decide +kernel
theorem single_bad : both 1 23 10 16 (1/5000) false = true := by decide +kernel
theorem double_good : both 2 47 21 34 (7/100000000) true = true := by decide +kernel
theorem double_bad : both 2 46 21 32 (7/100000000) false = true := by decide +kernel

end ResidualHall.Tariff
