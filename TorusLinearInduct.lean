import TorusLinearRows
import TorusRepeatInduct

namespace Torus.Linear
open Tall Repeat
variable {q a p k : ℕ}

theorem grow (hq : q.Prime) (hp : p.Prime)
    (range : Range q p)
    (up : tau p p ≤ p+1) (bound : IntersectionBound p)
    (prev : Rigid (q^a) p (q^k)) : Rigid (q*q^a) p (q^k) := by
  classical
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  intro S Y arc size good
  let B (r : ZMod q) := S (slot r (0 : Fin (q^a)))
  have rows (r : ZMod q) (u : Fin (q^a)) : S (slot r u) = B r :=
    prev _ _ (fun x => arc (slot r x)) (fun x => size (slot r x)) (restrict S Y good r) u 0
  let I := {t : ZMod q × XY p // t.2 ∈ B t.1}
  let R (i : I) := i.val.1
  let G (i : I) := i.val.2
  let L (i : I × Fin (q^a)) := (slot (R i.1) i.2, G i.1)
  have inj : Function.Injective L := by
    intro i j he
    have eq := Prod.mk.inj he
    obtain ⟨hr,hu⟩ := slot_inj eq.1
    exact Prod.ext (Subtype.ext (Prod.ext hr eq.2)) hu
  let F (i) := pt Y (L i)
  have mem (i : I × Fin (q^a)) : (L i).2 ∈ S (L i).1 := by
    simp only [L,rows]
    exact i.1.property
  have safe : Safe p (q*q^a) (q^k) Finset.univ G F := by
    intro i j l _ _ _ ij il jl
    exact good (L i) (L j) (L l) (mem i) (mem j) (mem l) (inj.ne ij) (inj.ne il) (inj.ne jl)
  have fx (i : I × Fin (q^a)) : ((F i).1 : ZMod q) = R i.1 := by
    rw [show (F i).1 = ((slot (R i.1) i.2).val : ℤ) from rfl, Int.cast_natCast,slot_mod]
  have hs (r) : B r = (part Finset.univ R r).image G := by
    ext z
    constructor
    · intro hz
      exact Finset.mem_image.mpr ⟨⟨(r,z),hz⟩,mem_part.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
    · intro hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      rw [← (mem_part.mp hi).2]
      exact i.property
  have eq := merge hq hp range up bound F safe fx hs
    (fun r => arc (slot r 0)) (fun r => size (slot r 0))
  intro i j
  obtain ⟨r,u,rfl⟩ := slots i
  obtain ⟨s,v,rfl⟩ := slots j
  rw [rows,rows,eq r s]

theorem rigid (hq : q.Prime) (hp : p.Prime)
    (range : Range q p)
    (up : tau p p ≤ p+1) (bound : IntersectionBound p) (a k : ℕ) :
    Rigid (q^a) p (q^k) := by
  induction a with
  | zero =>
    rw [pow_zero]
    intro S Y _ _ _ i j
    rw [Subsingleton.elim i j]
  | succ a ih =>
    rw [pow_succ']
    exact grow hq hp range up bound ih

#print axioms rigid
end Torus.Linear
