import TorusFiveArborSurvey
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

variable {m' n':ℕ}

theorem Level.tall (H:Level z B C p) (V:focus (scene (design z p) u)):
    ∀h v,masses (Plate z C p u) h v≤18:=by
  intro h v
  have E:1≤scene (design z p) u h ∧ scene (design z p) u h≤9:=by
    rcases V with ⟨i,X,Y,Z⟩|⟨i,X,Y,Z⟩|⟨i,X,Y,Z⟩|⟨i,X,Y,Z⟩|⟨i,X,Y,Z⟩
    all_goals
      have W:=mem_univ h
      rw [(Group.trio i).1] at W
      simp only [mem_insert,mem_singleton] at W
      rcases W with rfl|rfl|rfl <;> omega
  exact formSize E.2 (H.chartAt h u (by omega)) v

theorem Level.reduce (H:Level z B C p) (g:3<B) (V:focus (scene (design z p) u)):
    loss z C (augment p 2 u) 1≤17 ∧ loss z C (augment p 2 u) 2≤17:=by
  apply lowLoss (H.permitted g u) (H.tall V)
  rw [H.election]
  have:= (survey V).1
  omega

theorem Level.rejectAt (H:Level z B C p) (g:3<B) (V:Main (design z p) u m' n')
    (A:1≤m') (D:m'≤9) (E:1≤n') (F:n'≤9)
    (X:loss z C (augment p 2 u) 1=x) (Y:loss z C (augment p 2 u) 2=y)
    (P:reject m' n' x y) (Q:reject m' n' y x):False:=by
  subst x y
  obtain ⟨h,J,K,L⟩:=V
  exact P.elim Q D F (H.permitted g u) (i:=h)
    (J ▸ H.chartAt h u (by omega)) (K ▸ H.chartAt (h+1) u (by omega))
    (L ▸ H.chartAt (h-1) u (by omega))

#print axioms Level.reduce
#print axioms Level.rejectAt

end Torus.Pencil.Fuse.Arbor
