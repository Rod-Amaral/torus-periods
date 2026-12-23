import TorusFiveShareCut
namespace Torus.Block.Share
open Digits Interleave Refine Pencil
variable {a b d m n k p q t j r l x y h:ℕ} {z:ℕ → ℤ}

theorem forbid [Fact q.Prime] (hz : Feasible q a (h+1) z) (ab : a≤h+1) (room : p≤q*(q^k/2))
    {R : Top q 1 p → Point}
    (protect : ∀ i j l, i≠j → i≠l → j≠l → Line p (p^2) (R i) (R j) (R l) →
      i.1≠j.1 ∧ i.1≠l.1 ∧ j.1≠l.1)
    {x y w : Idx q 1 p a} (xy : x≠y) (xw : x≠w) (yw : y≠w)
    (L : Line (q^(1+a)) (q^(2+(k+1+h))) (pt k z x) (pt k z y) (pt k z w))
    (M : Line p (p^2) (R x.1) (R y.1) (R w.1)) : False := by
  obtain ⟨l,m,u,v,lx,ly,mx,my⟩ := L
  have proj : Line (q^1) (q^2) (pt k z x) (pt k z y) (pt k z w) := by
    have d : (↑(q^1:ℕ):ℤ) ∣ (↑(q^(1+a):ℕ):ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (by omega))
    have e : (↑(q^2:ℕ):ℤ) ∣ (↑(q^(2+(k+1+h)):ℕ):ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (by omega))
    exact ⟨l,m,u,v,lx.of_dvd d,ly.of_dvd e,mx.of_dvd d,my.of_dvd e⟩
  simp only [Int.natCast_pow] at lx ly mx my
  have F : Flat ((q:ℤ)^(1+a)) ((q:ℤ)^(2+(k+1+h))) (pt k z x) (pt k z y) (pt k z w) :=
    ⟨l*u,l*v,m*u,m*v,lx.symm,ly.symm,mx.symm,my.symm,by ring⟩
  obtain ⟨ij,il,jl⟩ := protect _ _ _ (separate hz ab room xy xw yw F)
    (separate hz ab room xw xy yw.symm F.swap)
    (separate hz ab room yw xy.symm xw.symm F.rotate) M
  exact base_cap (Tree.prime q) ((slotAt q).injective.ne ij) ((slotAt q).injective.ne il)
    ((slotAt q).injective.ne jl) (line_congr (projected x k z).1 (projected x k z).2
    (projected y k z).1 (projected y k z).2 (projected w k z).1 (projected w k z).2 proj)

#print axioms forbid

theorem full [Fact q.Prime] (ha : 0<a) (hp : p.Prime) (odd : 2<p) (co : p.Coprime q)
    (many : 2*q^1 ≤ p) (room : p≤q*(q^k/2)) :
    tau (p*q^(1+a)) (p^2*q^(2+heightIndex q a+k)) = 2*(p*q^(1+a)) := by
  have hq := Tree.prime q
  have low := index_le q ha
  obtain ⟨z,hz⟩ := attained q ha
  obtain ⟨h,hh⟩ := Nat.exists_eq_succ_of_ne_zero (show heightIndex q a≠0 by omega)
  rw [hh] at hz low ⊢
  rw [show 2+(h+1)+k=2+(k+1+h) by omega]
  have co' := co.mul_left (co.pow_left 2)
  have hc := (co'.pow_right (1+a)).mul_right (co'.pow_right (2+(k+1+h)))
  obtain ⟨R,protect⟩ := Digits.localCap p 1 2 1 (2*q^1) hp (by decide)
    (by simpa using many) (by rw [cost,ite_eq_right odd.ne'])
  have pro : ∀ i j l, i≠j → i≠l → j≠l → Line p (p^2) (R i) (R j) (R l) →
      i.1≠j.1 ∧ i.1≠l.1 ∧ j.1≠l.1 :=
    fun i j l ij il jl L => protect i j l ij il jl (by simpa using L)
  let e := (Fintype.equivFinOfCardEq (α:=Idx q 1 p a) (n:=2*(p*q^(1+a))) (by
    simp only [Idx,Top,Fintype.card_prod,Fintype.card_fin,pow_one,pow_add]
    ring)).symm
  have pick (i : Fin (2*(p*q^(1+a)))) := glue hc (R (e i).1) (pt k z (e i))
  choose f H using pick
  refine le_antisymm (tau_bound _ _) (le_tau (Nat.mul_pos hp.pos (Nat.pow_pos hq.pos)) ?_)
  refine ⟨f,?_⟩
  intro i j w ij iw jw L
  obtain ⟨a₁,a₂,a₃,a₄⟩ := H i
  obtain ⟨b₁,b₂,b₃,b₄⟩ := H j
  obtain ⟨c₁,c₂,c₃,c₄⟩ := H w
  obtain ⟨left,right⟩ := (split hc _ _ _).mp L
  exact forbid hz low room pro (e.injective.ne ij) (e.injective.ne iw) (e.injective.ne jw)
    (line_congr a₃ a₄ b₃ b₄ c₃ c₄ right) (line_congr a₁ a₂ b₁ b₂ c₁ c₂ left)

#print axioms full

end Torus.Block.Share
