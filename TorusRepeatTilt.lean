import TorusRepeatDigit

/-! A tilted partition of the q coarse rows is again a partition into arcs. -/
namespace Torus.Repeat
open Tall
variable {q a p n : ℕ} {ι : Type}

/-- Composing a coarse residue and a fine residue. -/
theorem join {x y : ℤ} {q w : ℕ}
    (h : x ≡ y [ZMOD q]) (h' : (x/q:ℤ) ≡ y/q [ZMOD w]) :
    x ≡ y [ZMOD (q*w:ℕ)] := by
  have he := (h'.mul_left' (c:=(q:ℤ))).add_left (x%q)
  rw [Int.emod_add_mul_ediv,show x%q = y%q from h,Int.emod_add_mul_ediv] at he
  rwa [Int.natCast_mul]

theorem coarse [NeZero q] (hq : q.Prime) (hp : p.Prime) (up : tau p p ≤ p+1)
    (V : Finset ι) (G : ι → XY p) (R : ι → ZMod q)
    (F : ι × Fin (q^a) → Point) (safe : Safe p (q*q^a) n V G F)
    (fx : ∀ i, ((F i).1 : ZMod q) = R i.1)
    (big : ∀ r, 3 ≤ (part V R r).card) (m : ℤ)
    (hy : ∀ i j, i.1 ∈ V → j.1 ∈ V → (F i).2 ≡ (F j).2 [ZMOD m])
    (c e : ZMod q) :
    let d (i : ι) : ZMod q := ↑((F (i,0)).2/m)
    let U := part V (fun i => R i-c*d i) e
    U.card ≤ p+1 ∧ (3 ≤ U.card → Arc (U.image G) ∧ (U.image G).card = U.card) := by
  classical
  intro d U
  let L (i) := (F i).1 - (c.val:ℤ)*((F i).2/m)
  let W (i) : ZMod (q^a) := ↑(L i/q)
  have sub (i : ι × Fin (q^a)) (hi : i.1 ∈ U) : i.1 ∈ V := (mem_part.mp hi).1
  have first (i : ι × Fin (q^a)) (hi : i.1 ∈ U) : (L i : ZMod q) = e := by
    have eq (j k) (hj : j.1 ∈ part V R (R i.1)) (hk : k.1 ∈ part V R (R i.1)) :
        (F j).1 ≡ (F k).1 [ZMOD q] := by
      rw [← ZMod.intCast_eq_intCast_iff,fx,fx]
      exact (mem_part.mp hj).2.trans (mem_part.mp hk).2.symm
    have hd := single_digit hq V G F safe m (part V R (R i.1))
      (fun _ h => (mem_part.mp h).1) (big _) eq hy i.1 (mem_part.mpr ⟨sub i hi,rfl⟩) 0 i.2
    have ed : (↑((F i).2/m) : ZMod q) = d i.1 := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hd
    unfold L
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,fx,ed]
    exact (mem_part.mp hi).2
  have move (i j) (hi : i.1 ∈ U) (hj : j.1 ∈ U) (eq : W i = W j) :
      ∃ b : ℤ, (F j).1-(F i).1 ≡ b*c.val [ZMOD (q*q^a:ℕ)] ∧ (F j).2-(F i).2 = b*m := by
    have low : L i ≡ L j [ZMOD q] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp ((first i hi).trans (first j hj).symm)
    have high : L i/q ≡ L j/q [ZMOD (q^a:ℕ)] := (ZMod.intCast_eq_intCast_iff _ _ _).mp eq
    have tot := join low high
    have hd := hy j i (sub j hj) (sub i hi)
    have E := Int.emod_add_mul_ediv (F j).2 m
    rw [show (F j).2 % m = (F i).2 % m from hd] at E
    refine ⟨(F j).2/m-(F i).2/m,?_,?_⟩
    · rw [Int.modEq_iff_dvd]
      convert Int.modEq_iff_dvd.mp tot.symm using 1
      unfold L
      ring
    · linear_combination Int.emod_add_mul_ediv (F i).2 m - E
  apply slice hp up U G W
  intro i j l hi hj hl ij il ne₁ ne₂ ne₃
  obtain ⟨u,ux,uy⟩ := move i j hi hj ij
  obtain ⟨v,vx,vy⟩ := move i l hi hl il
  exact safe i j l (sub i hi) (sub j hj) (sub l hl) ne₁ ne₂ ne₃
    ⟨u,v,c.val,m,ux,by rw [uy],vx,by rw [vy]⟩

end Torus.Repeat
