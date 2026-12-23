import TorusFiveArborClash
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem enough (H:Level z B C p) (P:Main (design z p) u 1 1)
    (Q:Plate z C p u h v=914) (w:K): 4≤masses (Plate z C p u) h w:=by
  have E:scene (design z p) u h=1:=by
    obtain ⟨A,D,E⟩:=ones P h
    rw [scene,A,D,E];rfl
  have U:=H.chartAt h u (by omega)
  rw [E] at U
  obtain ⟨b,A,D⟩:=bundled (by decide:1≤9) _ U
  have T:∀b∈bundles 1,∀s∈b.2,∀v w:K,row s v=914 → 4≤row s w/100:=by decide +kernel
  have V:=T b A _ D.1 v w
  rw [decode] at V
  exact V Q

theorem Level.noFirst (H:Level z B C p) (g:4<B) (P:Main (design z p) u 1 1)
    (X:loss z C (augment p 2 u) 1=0) (Y:loss z C (augment p 2 u) 2=0): False:=by
  have g3:3<B:=by omega
  obtain ⟨i,v,A,D,E⟩:=H.heavy g3 P X Y
  have H0:=H.roundAt g3 P X Y i v A
  have H1:=H.roundAt g3 P X Y (i+1) v D
  have H2:=H.roundAt g3 P X Y (i-1) v E
  have U:=enough H P D
  have V:=enough H P E
  have S:=H0.four
  apply clash (h:=i) (q:=augment (augment p 2 u) 3 v) H0.plan g (by simpa using S)
  · apply H0.big
    rw [plateBeam,beam,add_zero,sub_zero,masses,D,masses,E]
  · apply H1.light
    · rw [plateBeam,beam,add_zero,sub_zero,(by decide:∀i:K,i+1+1=i-1) i,add_sub_cancel_right,
        masses,E,masses,A]
    all_goals rw [plateBeam,beam,(by decide:∀i:K,i+1+1=i-1) i];exact le_trans (V _) (Nat.le_add_right _ _)
  apply H2.light
  · rw [plateBeam,beam,add_zero,sub_zero,(by decide:∀i:K,i-1-1=i+1) i,sub_add_cancel,masses,A,masses,D]
  all_goals rw [plateBeam,beam,(by decide:∀i:K,i-1-1=i+1) i];exact le_trans (U _) (Nat.le_add_left _ _)

#print axioms Level.noFirst

end Torus.Pencil.Fuse.Arbor
