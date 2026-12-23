import TorusFiveCrossSelect
namespace Torus.Transversal
open Finset Strips Stack
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} {I:Type} [Fintype I] {f:I→Point} {i j:I}


theorem apart (hc:c.Prime) (odd:2<c) (hr:0<r)
    (co:(c*c^(k+1)).Coprime (r*d))
    (h:Uniform (c*r) (c^(k+1)*d) f) (ne:i≠j)
    (x:col c (f i)=col c (f j))
    (y:low (c^k) (f i)=low (c^k) (f j)) (t:ZMod r) :
    readout t (f i)≠readout t (f j) := by
  intro w
  let L:=panel f t (readout t (f i))
  let u:L:=⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  let v:L:=⟨j,mem_filter.mpr ⟨mem_univ _,w.symm⟩⟩
  exact Mirror.Spin.vertical hc odd (full h co hc.pos hr t (readout t (f i))) (i:=u) (j:=v)
    (fun e=>ne (congrArg Subtype.val e)) x ((ZMod.intCast_eq_intCast_iff _ _ _).mp y.symm)

theorem align {P Q:Point}
    (m:(Int.gcd r (Q.2-P.2):ℤ) ∣ Q.1-P.1) :
    ∃t:ZMod r,readout t P=readout t Q := by
  obtain ⟨u,eu⟩:=m
  let t:=Int.gcdB r (Q.2-P.2)*u
  have E:((Q.2-P.2)*t)≡Q.1-P.1 [ZMOD r]:=by
    rw [Int.modEq_iff_dvd,eu,Int.gcd_eq_gcd_ab]
    refine ⟨Int.gcdA r (Q.2-P.2)*u,?_⟩
    unfold t
    ring
  refine ⟨(t:ZMod r),?_⟩
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_sub,Int.cast_sub] at E
  unfold readout col low
  linear_combination E

theorem obstruction (hc:c.Prime) (odd:2<c) (hr:0<r)
    (co:(c*c^(k+1)).Coprime (r*d))
    (h:Uniform (c*r) (c^(k+1)*d) f) (ne:i≠j)
    (x:col c (f i)=col c (f j)) (y:low (c^k) (f i)=low (c^k) (f j)) :
    ¬ (Int.gcd r ((f j).2-(f i).2):ℤ) ∣ (f j).1-(f i).1 := by
  intro m
  obtain ⟨t,e⟩:=align (P:=f i) (Q:=f j) m
  exact apart hc odd hr co h ne x y t e

#print axioms obstruction

end
end Torus.Transversal
