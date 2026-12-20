import TorusFiveProjection

/-! A constraint on six projected points with two singleton columns. -/
namespace Torus.Five
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {P : Plane} {x y : K}

theorem Arc.transverse (h : Arc P) (r : K) (hr : r ∈ P x)
    (u v : Fin 4 → K) (hx : ∀ i, u i ≠ x) (onP : ∀ i, v i ∈ P (u i))
    (inj : Function.Injective fun i => (u i,v i)) :
    Function.Injective fun i => (v i-r)/(u i-x) := by
  intro i j e
  have eq := h _ _ _ (hx i) (hx j) _ hr _ (onP i) _ (onP j) e
  refine inj (Prod.ext eq ?_)
  have q := congrArg (· * (u j-x)) e
  simp only [eq,div_mul_cancel₀ _ (sub_ne_zero.mpr (hx j))] at q
  exact sub_left_inj.mp q

theorem Arc.six (h : Arc P) (xy : x ≠ y) (X : (P x).Nonempty) (Y : (P y).Nonempty)
    {a b c d : K × K}
    (points : ∀ z ∈ [a,b,c,d], z.1 ≠ x ∧ z.1 ≠ y ∧ z.2 ∈ P z.1)
    (distinct : [a,b,c,d].Nodup) :
    (a.1-x)*(b.1-x)*(c.1-x)*(d.1-x) = (a.1-y)*(b.1-y)*(c.1-y)*(d.1-y) := by
  obtain ⟨r,hr⟩ := X
  obtain ⟨t,ht⟩ := Y
  let q := [a,b,c,d]
  let w (i : Fin 4) := q.get i
  let u (i : Fin 4) := (w i).1
  let v (i : Fin 4) := (w i).2
  have m (i : Fin 4) := points (w i) (List.get_mem q i)
  have nx (i : Fin 4) : u i ≠ x := (m i).1
  have ny (i : Fin 4) : u i ≠ y := (m i).2.1
  have nv (i : Fin 4) : v i ∈ P (u i) := (m i).2.2
  have inj : Function.Injective fun i => (u i,v i) := List.nodup_iff_injective_get.mp distinct
  have away (i : Fin 4) : (v i-r)/(u i-x) ≠ (t-r)/(y-x) :=
    fun e => ny i (h _ _ _ (nx i) xy.symm _ hr _ (nv i) _ ht e)
  have E := displacement (p:=5) (ι:=Fin 4) (by decide) x y r t xy u v nx ny
    (h.transverse r hr u v nx nv inj) (h.transverse t ht u v ny nv inj) away
  rw [Fin.prod_univ_four,Fin.prod_univ_four] at E
  exact E

#print axioms Arc.six
end Torus.Five
