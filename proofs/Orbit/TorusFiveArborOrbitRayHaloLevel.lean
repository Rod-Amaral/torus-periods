import TorusFiveArborOrbitRayHaloCluster
namespace Torus.Duplex.Ridge.Halo
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


def distance (a:ℕ) (g f:ℤ):ℕ:=
  Nat.findGreatest (fun d=>f ≡ g [ZMOD (2^d:ℕ)]) a

variable {g m z:ℤ}
theorem distance_bound (a:ℕ) (g f:ℤ):distance a g f≤a:=Nat.findGreatest_le a

theorem distance_le (D:d≤a):d≤distance a g m ↔ m ≡ g [ZMOD (2^d:ℕ)]:=by
  constructor
  · intro E
    apply baseEq E
    exact Nat.findGreatest_spec (P:=fun k=>m ≡ g [ZMOD (2^k:ℕ)])
      (Nat.zero_le a) (by simp [Int.ModEq])
  exact Nat.le_findGreatest (P:=fun k=>m ≡ g [ZMOD (2^k:ℕ)]) D

theorem distance_eq (D:d<a) (H:m ≡ g [ZMOD (2^d:ℕ)])
    (N:dig 2 (2^d) m≠dig 2 (2^d) g):distance a g m=d:=by
  have P:=(distance_le D.le).mpr H
  exact le_antisymm (le_of_not_gt (fun E=>N (digitEq (by decide:0<2) E
    ((distance_le (distance_bound _ _ _)).mp le_rfl)))) P

theorem same_distance (E:distance a g m=distance a g z) (x y:ZMod 2):
    Line 2 (2^a) (loc y m) (loc y z) (loc x g):=by
  let d:=distance a g m
  have D:d≤a:=distance_bound _ _ _
  have M:m ≡ g [ZMOD (2^d:ℕ)]:=(distance_le D).mp le_rfl
  have Z:z ≡ g [ZMOD (2^d:ℕ)]:=(distance_le D).mp E.le
  by_cases W:d=a
  · rw [W] at M Z
    exact Fair.twin ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (M.trans Z.symm))
  have L:d+1≤a:=by omega
  have N:¬m ≡ g [ZMOD (2^(d+1):ℕ)]:=fun H=>Nat.not_succ_le_self d ((distance_le L).mpr H)
  have N':¬z ≡ g [ZMOD (2^(d+1):ℕ)]:=fun H=>
    Nat.not_succ_le_self d (((distance_le L).mpr H).trans E.symm.le)
  have A:dig 2 (2^d) m≠dig 2 (2^d) g:=fun R=>N (by rw [pow_succ];exact advance M R)
  have B:dig 2 (2^d) z≠dig 2 (2^d) g:=fun R=>N' (by rw [pow_succ];exact advance Z R)
  have C:dig 2 (2^d) z=dig 2 (2^d) m:=(by decide:∀r s t:ZMod 2,r≠t→s≠t→ r = s) _ _ _ B A
  exact chase (b:=d+1) (by rw [pow_succ];exact advance (Z.trans M.symm) C) (fun H=>N H.symm)

end
end Torus.Duplex.Ridge.Halo
