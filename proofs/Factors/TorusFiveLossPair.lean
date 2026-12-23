import TorusFiveLossLine
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}


theorem Feasible.unequal (h:Feasible p 2 n z) (flat:¬Active (root p z)) {i j l t:F}
    (li:l≠i) (ne:root p (child z l) t≠root p (child z i) j)
    (lt:multRow (root p (child z l)) t<multRow (root p (child z i)) j) :
    ∃ r:F, Loss p 1 1 z (put i j.val) r ∧ load 2 1 r z (put i j.val)≠0 := by
  let f (i:F) := root p (child z i)
  have hj : j.val<p^1 := by rw [pow_one];exact ZMod.val_lt j
  have ht : t.val<p^1 := by rw [pow_one];exact ZMod.val_lt t
  let r := (f l t-f i j)/(l-i)
  have nr : r≠0 := div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li)
  have eq : f l t-r*l=f i j-r*i := by
    have tmp : r*(l-i)=f l t-f i j := div_mul_cancel₀ _ (sub_ne_zero.mpr li)
    linear_combination -tmp
  refine ⟨r,⟨nr,_,put_lt l ht,?_,?_⟩,?_⟩
  · rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,residue h.lip,residue h.lip]
    exact Classical.byContradiction (fun g => flat ⟨i,l,g⟩)
  · have a1 := h.line_load flat nr li eq
    have a2 := h.line_load flat nr li.symm eq.symm
    unfold f at eq
    rw [eq] at a2
    change load 2 1 r z (put i j.val)<load 2 1 r z (put l t.val)
    omega

  intro zero
  rw [load_step h.lip] at zero
  exact no_match li ht (Nat.eq_zero_of_add_eq_zero_right zero)
    ((second_match h.lip flat _ _ _ _ _).mpr eq)

theorem Feasible.last_two (odd:2<p) (hb:1≤b) (h:Feasible p 2 (n+1) z)
    (flat:¬Active (root p z)) (act:∀ i:F, Active (root p (child z i))) :
    Deficit p 1 b 1 z := by
  let f (i:F) := root p (child z i)
  obtain ⟨i,j,l,t,li,ne,lt⟩ := multRow.crossing odd f act ((h.restrict 0).duplicate odd)
  obtain ⟨u,uj,e⟩ := multRow.twin (lt_of_le_of_lt (show 1≤multRow (f l) t from multRow.pos _ _) lt)
  obtain ⟨s,w⟩ := (h.restrict i).slot (act i) uj e
  have one : 0<p^0 := by simp
  have sh := w 0 one
  rw [put_zero] at sh
  have hj : j.val<p^1 := by rw [pow_one];exact ZMod.val_lt j
  obtain ⟨r,w,_⟩ := h.unequal flat li ne lt
  refine ⟨_,put_lt i hj,{(0,s)},card_singleton _,?_,1,hb,r,by simp,w⟩
  intro u hu
  rw [mem_singleton.mp hu]
  exact ⟨Nat.zero_le _,sh.branch h⟩

#print axioms Feasible.unequal
#print axioms Feasible.last_two
end Torus.Pencil
