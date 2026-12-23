import TorusFiveArborTiltRigid
import TorusFiveArborTiltShared
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
variable {α:Type} {h:Finset ι→α} {u v:ℤ→ℤ}

open Law

variable {X:ι→α} [Fintype α] {W:Finset ι}

def Frame (X:ι→α) (W:Finset ι):Prop:=Set.InjOn X ↑W ∧ W.card=Fintype.card α

theorem Frame.onto (H:Frame X W) (x:α):∃i∈W,X i=x:=by
  have E:W.image X=univ:=eq_univ_of_card _
    ((card_image_of_injOn H.1).trans H.2)
  exact mem_image.mp (show x∈W.image X by rw [E];exact mem_univ _)

theorem Frame.one (H:Frame X W) (x:α):(W.filter fun i=>X i=x).card=1:=by
  obtain ⟨i,a,b⟩:=H.onto x
  apply card_eq_one.mpr
  refine ⟨i,?_⟩
  ext j
  rw [mem_filter,mem_singleton]
  exact ⟨fun h=>H.1 h.1 a (h.2.trans b.symm),by rintro rfl;exact ⟨a,b⟩⟩

def Complete (m:ℕ) (f:ι→Point) (V:Finset ι) (X:ι→α):Prop:=
  ∀t c:ℤ,let W:=pick m (fun y=>t*y+c) f V
         W.Nonempty → Frame X W

theorem Complete.unique (H:Complete m f V X):Columnar m f V X:=by
  intro t c i hi j hj
  exact (H t c ⟨i,hi⟩).1 hi hj

theorem Complete.equal (hm:0<m) (H:Complete m f V X) (U:Local m u) (x y:α):
    ((pick m u f V).filter fun i=>X i=x).card=((pick m u f V).filter fun i=>X i=y).card:=by
  let w (i:ι):ℤ:=(if X i=x then 1 else 0)-(if X i=y then 1 else 0)
  have E (v:ℤ→ℤ):response m v f w V∈(⊥:AddSubgroup ℤ) ↔
      ((pick m v f V).filter fun i=>X i=x).card=
        ((pick m v f V).filter fun i=>X i=y).card:=by
    simp [response,w,AddSubgroup.mem_bot,sum_sub_distrib,sub_eq_zero]
  have C:Cancel m (⊥:AddSubgroup ℤ):=by
    intro z h
    simpa [AddSubgroup.mem_bot,nsmul_eq_mul,hm.ne'] using h
  have L:Straight m f w V ⊥:=by
    intro t c
    rw [E]
    rcases (pick m (fun y=>t*y+c) f V).eq_empty_or_nonempty with e|e
    · simp [e]
    rw [(H _ _ e).one,(H _ _ e).one]
  exact (E u).mp (L.every hm C U)

theorem Complete.every (hm:0<m) (H:Complete m f V X)
    (U:Local m u) (N:(pick m u f V).Nonempty):Frame X (pick m u f V):=by
  have J:=H.unique.every hm U
  refine ⟨J,?_⟩
  obtain ⟨i,hi⟩:=N
  have E:(pick m u f V).image X=univ:=by
    apply eq_univ_of_forall
    intro x
    have L:0<((pick m u f V).filter fun j=>X j=x).card:=by
      rw [H.equal hm U x (X i)]
      exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    obtain ⟨j,hj⟩:=card_pos.mp L
    exact mem_image.mpr ⟨j,mem_filter.mp hj⟩
  rw [←card_image_of_injOn J,E,card_univ]

#print axioms Complete.every

end Rigid

end Torus.Projection
