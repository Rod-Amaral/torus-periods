import TorusFiveArborTiltFrame
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
variable {α:Type} {h:Finset ι→α} {u v:ℤ→ℤ}

open Law

variable {X:ι→α} [Fintype α] {W:Finset ι}
variable {M:Type} [AddCommGroup M] {Y:ι→M} {S:AddSubgroup (α→M)}

noncomputable def packet (X:ι→α) (Y:ι→M) (i:ι) (x:α):M:=if X i=x then Y i else 0
noncomputable def recordAt (X:ι→α) (Y:ι→M) (W:Finset ι):α→M:=∑i∈W,packet X Y i

theorem Frame.value (H:Frame X W) {i:ι} (hi:i∈W) (Y:ι→M):
    recordAt X Y W (X i)=Y i:=by
  simp only [recordAt,Finset.sum_apply]
  rw [sum_eq_single_of_mem i hi]
  · simp [packet]
  intro j hj ne
  exact ite_eq_right (fun e=>ne (H.1 hj hi e))

def Separated (S:AddSubgroup (α→M)):Prop:=
  ∀v w, v∈S → w∈S → ∀T:Finset α,Fintype.card α≤2*T.card →
    (∀x∈T,v x=w x) → v=w

theorem Complete.stable (hm:0<m) (H:Complete m f V X)
    (P:Straight m f (packet X Y) V S) (C:Cancel m S) (D:Separated S):
    Stable m f V (recordAt X Y):=by
  intro u v U L N G
  have E:=H.every hm U N
  let W:=pick m u f V∩pick m v f V
  have Z:0<W.card:=by
    have:=card_pos.mpr N
    unfold W
    omega
  have R:=H.every hm L ((card_pos.mp Z).mono inter_subset_right)
  have J:Set.InjOn X ↑W:=E.1.mono (by intro i h;exact (mem_inter.mp h).1)
  apply D _ _ (P.every hm C U) (P.every hm C L) (W.image X)
  · rw [card_image_of_injOn J,←E.2];exact G
  intro x hx
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  obtain ⟨a,b⟩:=mem_inter.mp hi
  exact (E.value a Y).trans (R.value b Y).symm

/-- All recorded data in a nonempty compatible selection coincide with
    those of a single constant selection. -/
theorem Complete.decode (hm:0<m) (H:Complete m f V X)
    (P:Straight m f (packet X Y) V S) (C:Cancel m S) (D:Separated S)
    (U:Local m u) (N:(pick m u f V).Nonempty):
    ∃x:ℤ,(pick m (fun _=>x) f V).Nonempty ∧
      recordAt X Y (pick m u f V)=recordAt X Y (pick m (fun _=>x) f V):=
  (H.stable hm P C D).all hm U N

#print axioms Complete.decode

end Rigid

end Torus.Projection
