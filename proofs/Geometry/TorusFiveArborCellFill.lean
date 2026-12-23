import TorusFiveArborCell
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

variable {j l t u:ZMod p} {n:ℕ}

/-- A saturated level inside a cell excludes every contribution from another row. -/
theorem entryFull (ha:0<a) (H:Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (flat:¬Active (root p z)) (V:Active (root p (child z i)))
    (li:l≠i) (other:Active (root p (child z l))) (j:ZMod p) (N:r≠0):
    ∃x<p^(a+1),cross (a+2) 2 r z i (put j x)=0:=by
  have U:=H.restrict i
  have q:=no_second U.lip U.free V j
  have Q:=entryQuiet H flat V li other j
  have R:=((U.restrict j).cut q).cut Q
  obtain ⟨x,hx,W⟩:=minimum_fill ha R N
  refine ⟨x,hx,?_⟩
  have L:=load_any (d:=2) H.free (put_lt i (put_lt j hx)) N
  rw [load_step H.lip,load_step U.lip,shift_load (Lip.sub U.lip j) q 1 r hx,
    shift_load (cut_lip (Lip.sub U.lip j) q) Q 0 r hx,W,
    pow_succ' p (a+1),pow_succ' p a,mul_add] at L
  exact Nat.eq_zero_of_le_zero (by omega)

theorem entryShare (ha:0<a) (H:Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (flat:¬Active (root p z)) (V:Active (root p (child z i)))
    (li:l≠i) (other:Active (root p (child z l)))
    (ui:u≠i) (hy:y<p^(a+2))
    (e:z (put i (put j 0)) ≡ z (put u y) [ZMOD (p:ℤ)^2]):
    z (put i (put j 0)) ≡ z (put u y) [ZMOD (p:ℤ)^3]:=by
  obtain ⟨c,hc⟩:=Int.modEq_iff_dvd.mp e
  by_contra no
  have nc:(c:ZMod p)≠0:=by
    intro zz
    apply no
    rw [Int.modEq_iff_dvd,hc,pow_succ]
    apply mul_dvd_mul_left
    rw [←Int.modEq_zero_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_zero]
    exact zz
  let r:=(c:ZMod p)/(u-i)
  have nr:r≠0:=div_ne_zero nc (sub_ne_zero.mpr ui)
  obtain ⟨x,hx,zero⟩:=entryFull ha H flat V li other j nr
  apply no_match ui hy zero
  have eq:=(entryMod H flat V li other j hx).of_dvd
    (pow_dvd_pow (p:ℤ) (by decide:3≤4))
  rw [matchAt,show 0+1+2=2+1 by decide,mul_assoc]
  apply ((Int.ModEq.refl (z (put u y))).sub eq).trans
  rw [hc,pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr ui)).symm

theorem entryTwo (L:Lip p z) (flat:¬Active (root p z))
    (C:root p (child z i) j=root p (child z u) t):
    z (put i (put j 0)) ≡ z (put u (put t 0)) [ZMOD (p:ℤ)^2]:=by
  have E:root p z i=root p z u:=Classical.byContradiction fun N=>flat ⟨i,u,N⟩
  have G:child z i (put j 0)≡child z u (put t 0) [ZMOD p]:=by
    rw [←ZMod.intCast_eq_intCast_iff,residue (Lip.sub L i),residue (Lip.sub L u)]
    exact C
  rw [digit_div L i,digit_div L u,E,sq]
  exact G.mul_left'.add_left _

#print axioms entryFull
#print axioms entryShare
#print axioms entryTwo

end Torus.Pencil.Arbor
