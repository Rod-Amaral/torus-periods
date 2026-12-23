import TorusFiveArborMirror
import TorusFiveSlackQuiet
import TorusFiveLossLine
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

variable {j l t:ZMod p} {n:ℕ}

/-- A second varying row creates external demand at every entry of the first row. -/
theorem entryHit (L:Lip p z) (flat:¬Active (root p z)) (li:l≠i)
    (other:Active (root p (child z l))) (j:ZMod p):
    ∃r:ZMod p,r≠0 ∧ cross 1 1 r z i j.val≠0:=by
  obtain ⟨t,W⟩:∃t:ZMod p,root p (child z l) t≠root p (child z i) j:=by
    obtain ⟨u,v,N⟩:=other
    by_contra! h
    exact N ((h u).trans (h v).symm)
  let r:=(root p (child z l) t-root p (child z i) j)/(l-i)
  have m:r*(l-i)=root p (child z l) t-root p (child z i) j:=
    div_mul_cancel₀ _ (sub_ne_zero.mpr li)
  refine ⟨r,div_ne_zero (sub_ne_zero.mpr W) (sub_ne_zero.mpr li),?_⟩
  intro E
  apply no_match li (by rw [pow_one];exact ZMod.val_lt t) E
  rw [second_match L flat]
  linear_combination -m

theorem entryQuiet (H:Feasible p (a+3) (n+3) z)
    (flat:¬Active (root p z)) (V:Active (root p (child z i)))
    (li:l≠i) (other:Active (root p (child z l))) (j:ZMod p):
    Quiet p (a+1) (Torus.Tree.cut p (a+1) (child (child z i) j)):=by
  obtain ⟨_,N,D⟩:=entryHit H.lip flat li other j
  exact forbid_lower H flat N D V

theorem entryPrefix (H:Feasible p (a+3) (n+3) z)
    (flat:¬Active (root p z)) (V:Active (root p (child z i)))
    (li:l≠i) (other:Active (root p (child z l))) (j:ZMod p):
    Prefix p (a+1) 2 (child (child z i) j):=by
  have U:=H.restrict i
  have q:=no_second U.lip U.free V j
  have Q:=entryQuiet H flat V li other j
  have B:=quietPrefix (cut_lip (Lip.sub U.lip j) q) Q
  intro x hx y hy
  rw [cut_diff (Lip.sub U.lip j) q hx hy,pow_succ']
  exact mul_dvd_mul_left _ (B x hx y hy)

theorem entryMod (H:Feasible p (a+3) (n+3) z)
    (flat:¬Active (root p z)) (V:Active (root p (child z i)))
    (li:l≠i) (other:Active (root p (child z l))) (j:ZMod p) (hx:x<p^(a+1)):
    z (put i (put j x)) ≡ z (put i (put j 0)) [ZMOD (p:ℤ)^4]:=by
  have W:=(entryPrefix H flat V li other j).mod_put (Lip.sub H.lip i) hx (Nat.pow_pos (prime p).pos)
  rw [Int.modEq_iff_dvd,dy H.lip,pow_succ']
  exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp W)

#print axioms entryHit
#print axioms entryQuiet
#print axioms entryPrefix
#print axioms entryMod

end Torus.Pencil.Arbor
