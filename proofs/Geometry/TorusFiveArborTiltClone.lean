import TorusFiveArborTiltNearSplit
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Near
open Transversal Strips
variable {x y:ℤ} {i j:ι} {W:Finset ι}

open Torus.Transfer Torus.Tree Torus.Square Digits

theorem clone [Fintype ι] [Fact p.Prime] (ha:0<a) (ab:a≤b) {Q:ι→Point}
    (H:Cap (p^a) (p^b) Q) (S:∀x y:ι,x≠y → Apart p a (Q x) (Q y)):
    2*Fintype.card ι≤tau (p^a) (p^b):=by
  let f (i:Fin 2 × ι):=tag p 0 (Q i.2) i.1.val
  have pair (i j l : Fin 2 × ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
      (h : Digits.Flat ((p:ℤ)^a) ((p:ℤ)^b) (f i) (f j) (f l)) : i.1 ≠ j.1 := by
    obtain ⟨i,x⟩ := i
    obtain ⟨j,y⟩ := j
    obtain ⟨l,u⟩ := l
    change i ≠ j
    intro e
    subst j
    have xy : x ≠ y := fun e => ij (Prod.ext rfl e)
    by_cases q : i = l
    · subst l
      exact H x y u xy (fun e=>il (Prod.ext rfl e)) (fun e=>jl (Prod.ext rfl e))
        (one_label (b:=b) (k:=0) (i:=i.val) (A:=Q x) (B:=Q y) (C:=Q u) h)
    have ht : 2 ≤ p^(0+1) := by simpa using (prime p).two_le
    apply two_labels (b:=b) (k:=0) (A:=Q x) (B:=Q y) (C:=Q u)
      ab ha (i.isLt.trans_le ht) (l.isLt.trans_le ht)
      (fun e => q (Fin.ext e)) _ _ _ h
    · exact (S x y xy).1
    · by_cases eq:x=u
      · subst u;rw [sub_self];exact dvd_zero _
      simpa using (S x u eq).2 0 ha (by simp)
    exact (S x y xy).2
  have hc : Cap (p^a) (p^b) f := by
    intro i j l ij il jl line
    obtain ⟨u,v,r,s,hx,hy,hz',hw⟩ := line
    simp only [Int.natCast_pow] at hx hy hz' hw
    have h : Digits.Flat ((p:ℤ)^a) ((p:ℤ)^b) (f i) (f j) (f l) :=
      ⟨u*r,u*s,v*r,v*s,hx.symm,hy.symm,hz'.symm,hw.symm,by ring⟩
    have d := pair i j l ij il jl h
    have e := pair i l j il ij jl.symm h.swap
    have g := pair j l i jl ij.symm il.symm h.rotate
    omega
  let e:Fin (2*Fintype.card ι)≃(Fin 2 × ι):=(Fintype.equivFinOfCardEq (by simp)).symm
  exact le_tau (Nat.pow_pos (prime p).pos) ⟨f ∘ e,
    fun _ _ _ a b c=>hc _ _ _ (e.injective.ne a) (e.injective.ne b) (e.injective.ne c)⟩

#print axioms clone

end Near

end Torus.Projection
