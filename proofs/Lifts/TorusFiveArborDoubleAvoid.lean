import TorusFiveArborDoubleCode
namespace Torus.Projection.Box.Cycle.Pattern
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {M:Site→ℕ} {x y z:Item M}

def Together (h:ℕ) (x y z:Item M):Prop:=
  ∀d:Site,Line (M d) (M d^height h) (localPt h x d) (localPt h y d) (localPt h z d)

theorem Together.turn (H:Together h x y z):Together h y z x:=by
  intro d
  obtain ⟨i,j,u,v,a,b,c,e⟩:=H d
  exact ⟨j-i,-i,u,v,by simpa [sub_mul] using c.sub a,by simpa [sub_mul] using e.sub b,
    by simpa using a.neg,by simpa using b.neg⟩

theorem Together.same (H:Together h x y z) {d:Site}
    (F:Fork (height h) (code x d) (code y d) (code z d)):x.2 d=y.2 d:=by
  have E:=column (Nat.zero_lt_of_lt (x.2 d).isLt) (H d) F
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [Int.ModEq,Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at E
  exact E

theorem Together.exclude (H:Together h x y z) {d:Site}
    (F:distinguish (kind x) (kind y) (kind z) d):False:=by
  have L:x.2 d=y.2 d:=H.same (F.2.extend _)
  exact F.1 (by rw [zone_bit,zone_bit,L])

theorem Together.repeat_pair (H:Together h x y z) (N:x≠y)
    (K:kind x=kind y) (U:kind x≠kind z):False:=
  distinct N K (funext fun d=>H.same (copy h K U d))

theorem Together.one_kind (H:Together h x y z) (N:x≠y)
    (K:kind x=kind y) (U:kind x=kind z) (F:Fork h (tail x) (tail y) (tail z)):False:=by
  apply distinct N K
  funext d
  apply H.same
  unfold code height
  rw [←K,←U]
  exact (F.after _ _).after _ _

theorem avoid (L:size M≤2^h) (A:x≠y) (B:x≠z) (C:y≠z):¬Together h x y z:=by
  intro H
  by_cases K:kind x=kind y
  · by_cases U:kind x=kind z
    · rcases triple (v:=tail y) (different L (distinct B U)) with F|F|F
      · exact H.one_kind A K U F
      · exact H.turn.one_kind C (K.symm.trans U) K.symm F
      exact H.turn.turn.one_kind B.symm U.symm (U.symm.trans K) F
    exact H.repeat_pair A K U
  by_cases U:kind x=kind z
  · exact H.turn.turn.repeat_pair B.symm U.symm (by rw [←U];exact K)
  by_cases T:kind y=kind z
  · exact H.turn.repeat_pair C T (Ne.symm K)
  obtain ⟨d,F|F|F⟩:=table _ _ _ K U T
  · exact H.exclude F
  · exact H.turn.exclude F
  exact H.turn.turn.exclude F

#print axioms avoid

end Torus.Projection.Box.Cycle.Pattern
