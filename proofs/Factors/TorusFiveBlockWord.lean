import TorusFiveBlockJump

namespace Torus.Block
open Digits Pencil
variable {q a h : ℕ} [Fact q.Prime] {z : ℕ → ℤ}

theorem of_word (ab : a≤h+1) (lip : Tree.Lip q z)
    (inj : ∀ i j : Fin (q^a), (q:ℤ)^h ∣ z j-z i → i=j)
    (free : ∀ i j k : Fin (q^a), i≠j → i≠k → j≠k →
      ¬Flat ((q:ℤ)^a) ((q:ℤ)^h) (pair q z i) (pair q z j) (pair q z k)) :
    Nonempty (Seed q a (h+1)) := by
  have hp := Tree.prime q
  have nz := Cube.nz q
  have hz : Feasible q a (h+1) z := by
    refine ⟨lip,?_⟩
    intro x hx y hy w hw xy xw yw L
    obtain ⟨l,m,r,s,lx,ly,mx,my⟩ := L
    simp only [Int.natCast_pow] at lx ly mx my
    have d : Flat ((q:ℤ)^a) ((q:ℤ)^(h+1))
        (Tree.pt q z x) (Tree.pt q z y) (Tree.pt q z w) :=
      ⟨l*r,l*s,m*r,m*s,lx.symm,ly.symm,mx.symm,my.symm,by ring⟩
    rw [pow_succ',←one_mul ((q:ℤ)^a)] at d
    apply free ⟨x,hx⟩ ⟨y,hy⟩ ⟨w,hw⟩ (fun e => xy (congrArg Fin.val e))
      (fun e => xw (congrArg Fin.val e)) (fun e => yw (congrArg Fin.val e))
    apply shrink one_ne_zero nz d <;> simp [Tree.pt,pair,mul_sub]
  let e := (Fintype.equivFinOfCardEq (α:=Fin 2 × Fin (q^a)) (n:=2*q^a) (by simp)).symm
  let F (i : Fin (2*q^a)) := word q 1 z (e i).1 (e i).2
  have sm (i : Fin 2) : i.val<q^1 := by rw [pow_one];exact i.isLt.trans_le hp.two_le
  refine ⟨⟨F,?_,?_⟩⟩
  · have diff (i j k : Fin (2*q^a)) (ij : i≠j) (ik : i≠k) (jk : j≠k)
        (L : Flat ((q:ℤ)^a) ((q:ℤ)^(1+h)) (F i) (F j) (F k)) : (e i).1 ≠ (e j).1 := by
      intro eq
      unfold F at L
      rw [←eq] at L
      exact one_block hz ab (sm (e i).1) (sm (e k).1) (e i).2 (e j).2 (e k).2
        (fun v => ij (e.injective (Prod.ext eq v)))
        (fun u v => ik (e.injective (Prod.ext (Fin.ext u) v)))
        (fun u v => jk (e.injective (Prod.ext (eq.symm.trans (Fin.ext u)) v))) L
    intro i j k ij ik jk L
    obtain ⟨l,m,r,s,lx,ly,mx,my⟩ := L
    simp only [Int.natCast_pow,add_comm h 1] at lx ly mx my
    have d : Flat ((q:ℤ)^a) ((q:ℤ)^(1+h)) (F i) (F j) (F k) :=
      ⟨l*r,l*s,m*r,m*s,lx.symm,ly.symm,mx.symm,my.symm,by ring⟩
    have v := diff i j k ij ik jk d
    have w := diff i k j ik ij jk.symm d.swap
    have u := diff j k i jk ij.symm ik.symm d.rotate
    omega
  intro i j d
  have mod : (F i).2 ≡ (F j).2 [ZMOD (q:ℤ)^1] :=
    Int.modEq_iff_dvd.mpr ((pow_dvd_pow _ (by omega : 1≤h+1)).trans d)
  have first : (↑(e i).1.val:ℤ) ≡ (e j).1.val [ZMOD (q:ℤ)^1] := low.symm.trans (mod.trans low)
  rw [←Int.natCast_pow,Int.natCast_modEq_iff] at first
  have same := first.eq_of_lt_of_lt (sm _) (sm _)
  simp only [F,word,same,add_sub_add_left_eq_sub,←mul_sub,pow_one] at d
  rw [pow_succ',Int.mul_dvd_mul_iff_left nz] at d
  exact e.injective (Prod.ext (Fin.ext same) (inj _ _ d))

#print axioms of_word
end Torus.Block
