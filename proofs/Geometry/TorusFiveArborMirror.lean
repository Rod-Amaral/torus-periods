import TorusFiveArborNineTimes
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

variable {j l:ZMod p} {n:ℕ}

abbrev twice (p a:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (i:ZMod p):ℕ→ℤ:=
  Torus.Tree.cut p a (child z i)

theorem doubleDiff (L:Lip p z) (q:Quiet p a (child z i)) (hx:x<p^a) (hy:y<p^a):
    z (put i y)-z (put i x)=(p:ℤ)^2*(twice p a z i y-twice p a z i x):=by
  rw [dy L,cut_diff (Lip.sub L i) q hx hy,sq,mul_assoc]

theorem onBranch (L:Lip p z) (q:Quiet p (a+1) (child z i))
    (j:ZMod p) (hx:x<p^a):
    z (put i (put j x))≡z (put i (put j 0)) [ZMOD (p:ℤ)^3]:=by
  have E:(twice p (a+1) z i (put j x):ZMod p)=twice p (a+1) z i (put j 0):=by
    rw [residue (cut_lip (Lip.sub L i) q),residue (cut_lip (Lip.sub L i) q)]
  rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at E
  rw [Int.modEq_iff_dvd,doubleDiff L q (put_lt j hx) (put_lt j (Nat.pow_pos (prime p).pos)),pow_succ _ 2]
  exact mul_dvd_mul_left _ E

theorem secondFull (ha:0<a)
    (H:Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (q:Quiet p (a+2) (child z i)) (V:Active (root p (twice p (a+2) z i)))
    (j:ZMod p) (N:r≠0):∃x<p^(a+1),cross (a+2) 2 r z i (put j x)=0:=by
  have S:Feasible p (a+2) (heightIndex p (a+1)+2) (twice p (a+2) z i):=(H.restrict i).cut q
  have Q:=no_second S.lip S.free V j
  have R:=(S.restrict j).cut Q
  obtain ⟨x,hx,U⟩:=minimum_fill ha R N
  refine ⟨x,hx,?_⟩
  have W:=load_any (d:=2) H.free (put_lt i (put_lt j hx)) N
  rw [load_step H.lip,shift_load (Lip.sub H.lip i) q 1 r (put_lt j hx),
    load_step S.lip,shift_load (Lip.sub S.lip j) Q 0 r hx,U,
    pow_succ' p (a+1),pow_succ' p a,mul_add] at W
  exact Nat.eq_zero_of_le_zero (by omega)

theorem mirrored (ha:0<a)
    (H:Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (q:Quiet p (a+2) (child z i)) (V:Active (root p (twice p (a+2) z i)))
    (li:l≠i) (hy:y<p^(a+2))
    (e:z (put i (put j 0)) ≡ z (put l y) [ZMOD (p:ℤ)^2]):
    z (put i (put j 0)) ≡ z (put l y) [ZMOD (p:ℤ)^3]:=by
  obtain ⟨c,hc⟩:=Int.modEq_iff_dvd.mp e
  by_contra no
  have nc:(c:ZMod p)≠0:=by
    intro zz
    apply no
    rw [Int.modEq_iff_dvd,hc,pow_succ]
    apply mul_dvd_mul_left
    rw [←Int.modEq_zero_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_zero]
    exact zz
  let r:=(c:ZMod p)/(l-i)
  have nr:r≠0:=div_ne_zero nc (sub_ne_zero.mpr li)
  obtain ⟨x,hx,zero⟩:=secondFull ha H q V j nr
  apply no_match li hy zero
  have eq:=onBranch H.lip q j hx
  rw [matchAt,show 0+1+2=2+1 by decide,mul_assoc]
  apply ((Int.ModEq.refl (z (put l y))).sub eq).trans
  rw [hc,pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

theorem quietPrefix (L:Lip p z) (q:Quiet p a z):Prefix p a 1 z:=
  fun _ hx _ hy=>q.deep L hx hy (k:=0) (by simp)

theorem noMirror (ha:0<a)
    (H:Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (q:Quiet p (a+2) (child z i)) (li:l≠i) (hy:y<p^(a+2))
    (e:z (put i 0) ≡ z (put l y) [ZMOD (p:ℤ)^2]):
    ¬Active (root p (twice p (a+2) z i)):=by
  intro V
  have E:Prefix p (a+2) 1 (child z i):=quietPrefix (Lip.sub H.lip i) q
  have pos:=Nat.pow_pos (prime p).pos (n:=a+1)
  have G (j:ZMod p):z (put i (put j 0)) ≡ z (put l y) [ZMOD (p:ℤ)^3]:=
    mirrored ha H q V li hy ((E.mod_put H.lip (put_lt j pos) (Nat.pow_pos (prime p).pos)).trans e)
  obtain ⟨j,k,N⟩:=V
  have D:=(G j).trans (G k).symm
  rw [Int.modEq_iff_dvd,doubleDiff H.lip q (put_lt j pos) (put_lt k pos),pow_succ _ 2] at D
  have W:= (mul_dvd_mul_iff_left (pow_ne_zero 2 (Int.natCast_ne_zero.mpr (prime p).ne_zero))).mp D
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,residue (cut_lip (Lip.sub H.lip i) q),
    residue (cut_lip (Lip.sub H.lip i) q)] at W
  exact N W

theorem extraPrefix (ha:0<a)
    (H:Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (q:Quiet p (a+2) (child z i)) (li:l≠i) (hy:y<p^(a+2))
    (e:z (put i 0) ≡ z (put l y) [ZMOD (p:ℤ)^2]):
    Prefix p (a+2) 2 (child z i):=by
  have V:=noMirror ha H q li hy e
  intro x hx t ht
  rw [cut_diff (Lip.sub H.lip i) q hx ht,sq]
  apply mul_dvd_mul_left
  obtain ⟨j,u,_,rfl⟩:=breakdown hx
  obtain ⟨k,w,_,rfl⟩:=breakdown ht
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,residue (cut_lip (Lip.sub H.lip i) q),
    residue (cut_lip (Lip.sub H.lip i) q)]
  exact Classical.byContradiction fun N=>V ⟨j,k,N⟩

theorem twinsThree (ha:0<a)
    (H:Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (price:heightIndex p (a+1)+2≤heightIndex p (a+2))
    (qi:Quiet p (a+2) (child z i)) (ql:Quiet p (a+2) (child z l))
    (li:l≠i) (eq:root p z l=root p z i):
    ∃v:ℤ,∀s:ZMod p,s=i ∨ s=l → ∀x<p^(a+2),z (put s x)≡v [ZMOD (p:ℤ)^3]:=by
  have R:z (put i 0)≡z (put l 0) [ZMOD (p:ℤ)^1]:=by
    rw [pow_one,←ZMod.intCast_eq_intCast_iff,residue H.lip,residue H.lip]
    exact eq.symm
  have W:=H.same_next (by omega) (by omega : heightIndex p (a+1)+3≤heightIndex p (a+2)+1)
    (quietPrefix (Lip.sub H.lip i) qi) (quietPrefix (Lip.sub H.lip l) ql) li R
  have pos:=Nat.pow_pos (prime p).pos (n:=a+2)
  have X:=extraPrefix ha H qi li pos W
  have Y:=extraPrefix ha H ql li.symm pos W.symm
  have T:=H.same_next (by omega) (by omega:heightIndex p (a+1)+3≤heightIndex p (a+2)+2) X Y li W
  refine ⟨z (put i 0),?_⟩
  rintro s (rfl|rfl) x hx
  · exact X.mod_put H.lip hx pos
  exact (Y.mod_put H.lip hx pos).trans T.symm

#print axioms noMirror
#print axioms extraPrefix
#print axioms twinsThree
#print axioms secondFull
#print axioms mirrored

end Torus.Pencil.Arbor
