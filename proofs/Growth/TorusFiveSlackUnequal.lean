import TorusFiveSlackQuiet
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y h:ℕ} {r i l:ZMod p} {S:Finset (ℕ × ZMod p)}


variable {j t:ZMod p}

theorem second_gap (u:Feasible p (a+3) (n+3) z)
    (flat:¬Active (root p z)) (nr:r≠0) (f:cross 1 1 r z i j.val≠0)
    (act:Active (root p (child z i))) (hx:x<p^(a+1)) (l t:F) :
    (cross 1 1 r z l t.val-cross 1 1 r z i j.val)*p^(a+1)≤
      gap (a+3) 1 r z (put i (put j x)) := by
  have E:(p:ℤ)^1 ∣ z (put l (put t x))-z (put i (put j x)):=by
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,residue u.lip,residue u.lip]
    exact Classical.byContradiction (fun g => flat ⟨i,l,g⟩)
  have w:=le_gap (put_lt l (put_lt t hx)) E r
  rw [load_step u.lip,load_step u.lip,scale_cross u.lip flat,scale_cross u.lip flat,
    no_internal u flat nr f act hx] at w
  rw [Nat.sub_mul,show a+3=a+1+1+1 from rfl];omega

theorem crossing_slope (hz:Lip p z) (flat:¬Active (root p z))
    (li:l≠i) (ne:root p (child z l) t≠root p (child z i) j)
    (lt:multRow (root p (child z l)) t<multRow (root p (child z i)) j) :
    ∃r:F,r≠0 ∧ cross 1 1 r z i j.val≠0 ∧ cross 1 1 r z i j.val<cross 1 1 r z l t.val := by
  let f (i:F) := root p (child z i)
  have ht:t.val<p^1:=by rw [pow_one];exact ZMod.val_lt t
  let r := (f l t-f i j)/(l-i)
  have nr : r≠0 := div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li)
  have eq : f l t-r*l=f i j-r*i := by
    have tmp : r*(l-i)=f l t-f i j := div_mul_cancel₀ _ (sub_ne_zero.mpr li)
    linear_combination -tmp
  refine ⟨r,nr,fun zero=> no_match li ht zero ((second_match hz flat r i j l t).mpr eq),?_⟩
  have L:=cross_total hz flat r i j
  have R:=cross_total hz flat r l t
  unfold f at eq
  rw [eq] at R
  omega

#print axioms second_gap

end Torus.Pencil
