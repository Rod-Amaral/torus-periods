import TorusFiveArborTrineOuter
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}

theorem renew (H:Feasible 3 (a+2) n z)
    (T:Tint 3 (a+2) d z f) (sparse:∀l:F,l≠i → groupSize 3 (a+1) (f ∘ put l) A≤q):
    Small a d (2*q/3) (child z i) (f ∘ put i) A:=by
  constructor
  · intro x X U w Z V
    have Q:=(T.diff (put_lt i X) (put_lt i Z)).mp (U.trans V.symm)
    rw [dy H.lip,pow_succ'] at Q
    exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp Q
  intro x X C r R
  have U (s:F) (S:s∈units 3) := load_any (d:=d) H.free (put_lt i X) (mem_units.mp S)
  have V: (∑s∈units 3,load (a+2) d s z (put i x)) ≤ (3-1)*3^(a+1):=by
    simpa only [sum_const,units_card,smul_eq_mul] using sum_le_sum U
  simp_rw [load_step H.lip] at V
  rw [sum_add_distrib] at V
  have Z:=exterior T sparse X C
  have L:3*load (a+1) d r (child z i) x≤∑s∈units 3,3*load (a+1) d s (child z i) x:=
    single_le_sum (f:=fun s=>3*load (a+1) d s (child z i) x) (fun _ _=>Nat.zero_le _) (mem_units.mpr R)
  omega

theorem row_upper (g:F→ℕ) (M:∀l:F,l≠i→g l≤q):∑l:F,g l≤g i+2*q:=by
  have P:=sum_le_sum (s:=univ.erase i) (f:=g) (g:=fun _=>q) (fun l W=>M l (mem_erase.mp W).1)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul] at P
  rw [←add_sum_erase _ _ (mem_univ i)]
  exact Nat.add_le_add_left P _

theorem few_rows (H:Lip 3 z)
    (M:∀l:F,l≠i→groupSize 3 m (f ∘ put l) A≤q):
    low (m+1) (t+1) D z f A ≤ low m t D (child z i) (f ∘ put i) A+2*q:=by
  rw [low_sum H]
  exact row_upper _ fun l L=>low_bound.trans (M l L)

end Torus.Pencil.Arbor.Depth.Trine
