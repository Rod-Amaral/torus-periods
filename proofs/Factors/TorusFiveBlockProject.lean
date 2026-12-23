import TorusFiveBlockSeparate

namespace Torus.Block
open Digits Pencil
variable {q a b c k h p : ℕ} [Fact q.Prime] {z : ℕ → ℤ}
abbrev Top (q b p : ℕ) := Fin (2*q^b) × Fin (p^1)
abbrev Idx (q b p a : ℕ) := Top q b p × Fin (q^a)

structure Seed (q b c : ℕ) where
  pt : Fin (2*q^b) → Point
  free : Cap (q^b) (q^c) pt
  inj : ∀ i j, (q:ℤ)^c ∣ (pt j).2-(pt i).2 → i=j

variable (A : Seed q b c)

def loc (k : ℕ) (z : ℕ → ℤ) (x : Idx q b p a) :=
  tile q b c k z (A.pt x.1.1) x.1.2 x.2

theorem separate (hz : Feasible q a (h+1) z) (ab : a≤h+1) (bk : b≤k) (room : p≤q^k)
    {x y w : Idx q b p a} (xy : x≠y) (xw : x≠w) (yw : y≠w)
    (L : Flat ((q:ℤ)^(b+a)) ((q:ℤ)^(c+(k+h))) (loc A k z x) (loc A k z y) (loc A k z w)) :
    x.1≠y.1 := by
  intro eq
  have hp := Tree.prime q
  have nz : (q:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have ne : x.2≠y.2 := fun e => xy (Prod.ext eq e)
  unfold loc at L
  rw [←eq] at L
  by_cases same : x.1.1=w.1.1
  · have size (i : Fin (p^1)) : i.val < q^k := (i.isLt.trans_eq (pow_one p)).trans_le room
    rw [←same,pow_add,pow_add _ c] at L
    apply one_block hz ab (size x.1.2) (size w.1.2) x.2 y.2 w.2 ne
      (fun e d => xw (Prod.ext (Prod.ext same (Fin.ext e)) d))
      (fun e d => yw (Prod.ext (eq.symm.trans (Prod.ext same (Fin.ext e))) d))
    apply shrink (pow_ne_zero b nz) (pow_ne_zero c nz) L <;> simp [tile,word,mul_sub]
    ring
  exact apart hz ab bk (fun d => same (A.inj _ _ d)) _ _ _ _ _ ne L

omit [Fact q.Prime] in
theorem projected (x : Idx q b p a) (k : ℕ) (z : ℕ → ℤ) :
    (loc A k z x).1 ≡ (A.pt x.1.1).1 [ZMOD (q^b:ℕ)] ∧
    (loc A k z x).2 ≡ (A.pt x.1.1).2 [ZMOD (q^c:ℕ)] := by
  simp only [loc,tile,Nat.cast_pow]
  exact ⟨low_dvd (dvd_refl _), low_dvd (dvd_refl _)⟩

theorem forbid (hz : Feasible q a (h+1) z) (ab : a≤h+1) (bk : b≤k) (room : p≤q^k)
    {R : Top q b p → Point}
    (protect : ∀ i j l, i≠j → i≠l → j≠l → Line p (p^2) (R i) (R j) (R l) →
      i.1≠j.1 ∧ i.1≠l.1 ∧ j.1≠l.1)
    {x y w : Idx q b p a} (xy : x≠y) (xw : x≠w) (yw : y≠w)
    (L : Line (q^(b+a)) (q^(c+(k+h))) (loc A k z x) (loc A k z y) (loc A k z w))
    (M : Line p (p^2) (R x.1) (R y.1) (R w.1)) : False := by
  obtain ⟨l,m,u,v,lx,ly,mx,my⟩ := L
  have proj : Line (q^b) (q^c) (loc A k z x) (loc A k z y) (loc A k z w) := by
    have d : (↑(q^b:ℕ):ℤ) ∣ (↑(q^(b+a):ℕ):ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (by omega))
    have e : (↑(q^c:ℕ):ℤ) ∣ (↑(q^(c+(k+h)):ℕ):ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (by omega))
    exact ⟨l,m,u,v,lx.of_dvd d,ly.of_dvd e,mx.of_dvd d,my.of_dvd e⟩
  simp only [Int.natCast_pow] at lx ly mx my
  have F : Flat ((q:ℤ)^(b+a)) ((q:ℤ)^(c+(k+h))) (loc A k z x) (loc A k z y) (loc A k z w) :=
    ⟨l*u,l*v,m*u,m*v,lx.symm,ly.symm,mx.symm,my.symm,by ring⟩
  obtain ⟨ij,il,jl⟩ := protect _ _ _ (separate A hz ab bk room xy xw yw F)
    (separate A hz ab bk room xw xy yw.symm F.swap)
    (separate A hz ab bk room yw xy.symm xw.symm F.rotate) M
  exact A.free _ _ _ ij il jl (line_congr (projected A x k z).1 (projected A x k z).2
    (projected A y k z).1 (projected A y k z).2 (projected A w k z).1 (projected A w k z).2 proj)

#print axioms forbid
end Torus.Block
