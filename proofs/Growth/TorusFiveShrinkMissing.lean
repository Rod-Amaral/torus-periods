import TorusFiveShrinkPart
namespace Torus.Pencil.Ternary
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
open Torus.Pencil.Trio.Deeper
variable {u v w:ℕ→ℤ} {m:ℕ}


theorem enough (h:IsLeast {M|SetPeriod (3^(a+6)) M} (3*(3^(a+6))^2)) :
    HasSet (3^(a+6)) (27*3^(a+6)) (26*3^(a+3)) := by
  obtain ⟨w,cap,v⟩:=(fixed_ratio (a:=a+2)).mp h
  rw [show 81*3^(a+2+4)=3^(a+2+8) by rw [show 81=(3:ℕ)^4 by decide,←pow_add];congr 1;omega] at cap
  obtain ⟨_,_,p,r⟩:=twenty_six (a:=a) (v.expand cap)
  exact p.has (one_lt_pow₀ (by decide) (by omega)) (by positivity) r

theorem must_grow (e:¬HasSet (3^(a+6)) (27*3^(a+6)) (26*3^(a+3))) :
    ∀M, SetPeriod (3^(a+6)) M → 9*(3^(a+6))^2 ∣ M:=by
  intro M v
  obtain ⟨h,g⟩:=all_widths (3^(a+6)) (one_lt_pow₀ (by decide) (by omega))
  apply dvd_trans _ (g _ v)
  rw [power_index (prime 3) (by omega)] at h ⊢
  have b:=odd_index (p:=3) (a:=a+6) (by omega) (by decide)
  have f:2*(a+6)+1≠heightIndex 3 (a+6):=by
    intro w
    rw [←w,pow_succ' 3 (2*(a+6)),mul_comm 2 (a+6),pow_mul] at h
    exact e (enough h)
  rw [show 9=(3:ℕ)^2 by decide,←pow_mul,←pow_add]
  exact pow_dvd_pow _ (by omega)

#print axioms enough
#print axioms must_grow

end Torus.Pencil.Ternary
