import TorusFiveArborSwitchEdge
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {F:Finset (Event ι 2)} {u₁ v₁:ZMod 2} {x₁:ι→ZMod 2}

def Valid (F:Finset (Event ι 2)):Prop:=
  Set.univ∉F ∧ ∀i u,Walk F i i u → u=0

def part (F:Finset (Event ι 2)) (i:ι):Set ι:={j|∃u,Walk F j i u}

theorem contains (F:Finset (Event ι 2)) (i:ι):(part F i).Nonempty:=
  ⟨i,0,Walk.stay _⟩

theorem Walk.part_eq (W:Walk F i j u₁):part F i=part F j:=by
  ext l
  exact ⟨fun ⟨_,K⟩=>⟨_,K.join W⟩,fun ⟨_,K⟩=>⟨_,K.join W.back⟩⟩

noncomputable def root (F:Finset (Event ι 2)) (i:ι):ι:=
  (contains F i).choose

theorem Walk.same (W:Walk F i j u₁):root F i=root F j:=by
  have P {A B:Set ι} (h:A.Nonempty) (k:B.Nonempty) (E:A=B):h.choose=k.choose:=by
    subst B
    rfl
  exact P _ _ W.part_eq

theorem path (F:Finset (Event ι 2)) (i:ι):∃u,Walk F (root F i) i u:=
  (contains F i).choose_spec

noncomputable def color (F:Finset (Event ι 2)) (i:ι):ZMod 2:=(path F i).choose

theorem chosen (F:Finset (Event ι 2)) (i:ι):Walk F (root F i) i (color F i):=
  (path F i).choose_spec

theorem Valid.color (H:Flow.Listed F) (V:Valid F):Avoids F (Switch.color F):=by
  rw [edges H]
  refine ⟨V.1,?_⟩
  intro i j u E
  have K:=chosen F j
  rw [←(Walk.link E).same] at K
  have B:=V.2 _ _ (((chosen F i).join (.link E)).join K.back)
  linear_combination -B

theorem criterion (H:Flow.Listed F):
    (∃x,Avoids F x) ↔ Valid F:=by
  refine ⟨?_,fun V=>⟨_,V.color H⟩⟩
  rintro ⟨x,K⟩
  obtain ⟨N,U⟩:=(edges H).mp K
  exact ⟨N,fun _ _ W=>(W.sum U).symm.trans (sub_self _)⟩

#print axioms Valid.color
#print axioms criterion

end Switch

end Repair

end Torus.Compression
