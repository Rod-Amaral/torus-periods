import TorusFiveSlackSum
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y h:ℕ} {r i l:ZMod p} {S:Finset (ℕ × ZMod p)}


theorem waste_part {a:ℕ} (u:S⊆Allowed p (b+1)) :
    (∑w∈S,gap a w.1 w.2 z x)≤waste p a b z x :=
  sum_le_sum_of_subset u

theorem join_bound {A:Type} {X Y:Finset A} {u v:A→ℕ} (sub:X⊆Y)
    (le:∀t∈Y,u t≤v t) (empty:∀t∈X,u t=0) :
    (∑ t∈X,v t)+(∑ t∈Y,u t) ≤ ∑ t∈Y,v t := by
  classical
  rw [←sum_sdiff sub (f:=u),←sum_sdiff sub (f:=v),sum_eq_zero empty,add_zero,add_comm]
  exact Nat.add_le_add_right (sum_le_sum (fun t ht=>le t (mem_sdiff.mp ht).1)) _

theorem waste_add (lip:Lip p z) (sub:S⊆Allowed p (b+1))
    (empty:∀w∈S,gap a w.1 w.2 (child z i) x=0) :
    (∑w∈S,gap (a+1) w.1 w.2 z (put i x))+p*waste p a b (child z i) x≤
      waste p (a+1) b z (put i x) := by
  rw [waste,waste,mul_sum]
  exact join_bound sub (fun _ _=>gap_branch lip i _ _ _ _)
    (fun w hw=>by rw [empty w hw,mul_zero])

theorem waste_single (lip:Lip p z) (hr:r≠0) (q:Quiet p a (child z i)) (x b:ℕ) :
    gap (a+1) 0 r z (put i x)+p*waste p a b (child z i) x≤
      waste p (a+1) b z (put i x) := by
  have sub:({(0,r)}:Finset (ℕ×F)) ⊆ Allowed p (b+1):=
    singleton_subset_iff.mpr (allowed_iff.mpr ⟨by omega,.inl hr⟩)
  have e:=waste_add (i:=i) (x:=x) (a:=a) lip sub (by
    intro w hw;rw [mem_singleton.mp hw];exact gap_zero q hr _)
  rwa [sum_singleton] at e

theorem waste_active (u:Feasible p (a+1) n z) (v:Active (root p z)) (li:l≠i)
    (eq:root p z l=root p z i) (hx:x<p^a) (b:ℕ) :
    p^a+p*waste p a b (child z i) x≤waste p (a+1) b z (put i x) := by
  obtain ⟨r,w⟩:=u.slot v li eq
  have s:=w x hx
  exact le_trans (Nat.add_le_add_right s.gap _)
    (waste_single u.lip s.1 (no_second u.lip u.free v i) _ _)

#print axioms waste_active

end Torus.Pencil
