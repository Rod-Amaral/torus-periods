import TorusFiveSpinVertical
namespace Torus.Transversal
open Finset Strips Stack
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} {I:Type} [Fintype I] {f:I→Point} {i j:I}

def readout (r:ZMod c) (u:Point) := col c u-r*low c u

def panel (f:I→Point) (r t:ZMod c) := univ.filter (fun i=>readout r (f i)=t)

theorem vertical_line {u v w:Point} {t:ZMod c} (hc:0<c)
    (e:readout t v=readout t u) (g:readout t w=readout t u) : Line c d u v w := by
  let _:NeZero c:=⟨hc.ne'⟩
  have eq {v} (h:readout t v=readout t u) :
      v.1-u.1 ≡ (v.2-u.2)*(t.val:ℤ) [ZMOD c] := by
    rw [←ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    unfold readout col low at h
    linear_combination h
  exact ⟨v.2-u.2,w.2-u.2,t.val,1,eq e,by simp,eq g,by simp⟩
theorem retain (h:Uniform (a*c) (b*d) f) (co:(a*b).Coprime (c*d)) (hc:0<c) (r t:ZMod c) :
    Cap a b (fun i : panel f r t => f i.val) := by
  have inj := Subtype.val_injective (p:=fun i => i∈panel f r t)
  have x (i:panel f r t) := (mem_filter.mp i.property).2
  intro i j k ij ik jk L
  exact h.2 _ _ _ (inj.ne ij) (inj.ne ik) (inj.ne jk)
    ((Torus.split co _ _ _).mpr ⟨L,vertical_line hc ((x j).trans (x i).symm) ((x k).trans (x i).symm)⟩)

theorem full (h:Uniform (a*c) (b*d) f) (co:(a*b).Coprime (c*d))
    (ha:0<a) (hc:0<c) (r t:ZMod c) :
    Uniform a b (fun i : panel f r t => f i.val) := by
  let _ : NeZero c:=⟨hc.ne'⟩
  have upper (u) (_:u∈(univ:Finset (ZMod c))) : (panel f r u).card ≤ 2*a := by
    let e := (equivFin (panel f r u)).symm
    exact row_bound ha ⟨fun i=> f (e i),fun _ _ _ ij ik jk=>retain h co hc r u _ _ _
      (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)⟩
  have count : ∑ u:ZMod c, (panel f r u).card=∑ _u:ZMod c, 2*a := by
    unfold panel
    rw [sum_card_fiberwise_eq_card_filter univ univ (fun i=>readout r (f i))]
    simp [h.1,ZMod.card]
    ring
  exact ⟨(Fintype.card_coe _).trans ((sum_eq_sum_iff_of_le upper).mp count t (mem_univ _)),
    retain h co hc r t⟩

#print axioms full
end
end Torus.Transversal
