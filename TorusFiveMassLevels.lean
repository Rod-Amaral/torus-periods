import TorusFivePackets

/-! Each of the 450 minimal triples is excluded by one of
    six applications of the three-column bound. -/
namespace Torus.Five.Profile.Mass
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {A B C : K → ℕ} {x y z : K}

theorem impossible (a : ∀ i, A i ≤ 5) (b : ∀ i, B i ≤ 5) (c : ∀ i, C i ≤ 5)
    (pa : 11 ≤ ∑ i, A i) (pb : 8 ≤ ∑ i, B i) (pc : 8 ≤ ∑ i, C i)
    (test : ∀ i j k, 0 < i → 0 < j → 0 < k → i+j+k=7 →
      test3 (count A i) (count B j) (count C k)) : False := by
  obtain ⟨p,hp,p1,p2,p3,p4⟩ := picked A a pa (t:=4) checked0
  obtain ⟨q,hq,q1,q2,q3,q4⟩ := picked B b pb (t:=4) checked1
  obtain ⟨r,hr,r1,r2,r3,_⟩ := picked C c pc (t:=3) checked2
  have contra {i j k x y z : ℕ} (a : x ≤ count A i) (b : y ≤ count B j) (c : z ≤ count C k)
      (t : test3 (count A i) (count B j) (count C k)) (e : big x y z=true) : False := by
    unfold big at e
    have := of_decide_eq_true e
    unfold test3 at t
    omega
  have eq := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked _ hp) _ hq) _ hr
  simp only [clash,Bool.or_eq_true] at eq
  rcases eq with ((((e|e)|e)|e)|e)|e
  · exact contra p1 q3 r3 (test _ _ _ (by decide) (by decide) (by decide) rfl) e
  · exact contra p2 q2 r3 (test _ _ _ (by decide) (by decide) (by decide) rfl) e
  · exact contra p2 q4 r1 (test _ _ _ (by decide) (by decide) (by decide) rfl) e
  · exact contra p3 q2 r2 (test _ _ _ (by decide) (by decide) (by decide) rfl) e
  · exact contra p3 q3 r1 (test _ _ _ (by decide) (by decide) (by decide) rfl) e
  · exact contra p4 q1 r2 (test _ _ _ (by decide) (by decide) (by decide) rfl) e

#print axioms impossible
end Torus.Five.Profile.Mass
