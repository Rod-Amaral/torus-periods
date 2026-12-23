import TorusFiveArborRetain
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def clean (M:Map') (x:ℕ):Prop :=
  permits M x x ∧ ∀h u:K,retains (M h u)
    (beam (masses M) h u 1) (beam (masses M) h u 2) (beam (masses M) h u 0) x

theorem ones (P:Main M u 1 1) (h:K):
    M h u=777 ∧ beam (populations M) h u 1=0 ∧ beam (populations M) h u 2=0:=by
  obtain ⟨i,X,Y,Z⟩:=P
  have E:scene M u h=1:=by
    have D:=mem_univ h
    rw [(Group.trio i).1] at D
    simp only [mem_insert,mem_singleton] at D
    rcases D with rfl|rfl|rfl <;> assumption
  unfold scene badge at E
  dsimp only at E
  split_ifs at E <;> omega

theorem Level.clear (H:Level z B C p) (g:3<B) (P:Main (design z p) u 1 1)
    (X:loss z C (augment p 2 u) 1=x) (Y:loss z C (augment p 2 u) 2=x):
    clean (Plate z C p u) x:=by
  have Wit:=H.permitted g u
  rw [X,Y] at Wit
  refine ⟨Wit,?_⟩
  intro h v
  obtain ⟨D,E,F⟩:=ones P h
  have U:=H.withinAt h u
  have T:=H.play h u v
  dsimp only at T U
  rw [E,F] at T U
  have W:=lookup7 (H.rows h u) U D v
  rw [←plateBeam,←plateBeam,←plateBeam]
  unfold Plate
  rw [E,F]
  apply additional W T
  let q:=augment p 2 u
  let s:=augment q 3 v
  have A:s≡q [ZMOD (3:ℤ)^3]:=(keep q 1 v).symm
  have L (r:K):loss z C s r=loss z C q r:=by unfold loss;rw [sameFund z C 3 r A]
  have Q:paid z C s 3=162:=(pay_same z C A).trans (H.expense u)
  intro k l m R S V
  apply adjust (p:=s) H.site.state g Q
  · rw [L,X];exact R
  · rw [L,Y];exact S
  rw [L,L,X,Y];exact V

#print axioms Level.clear

end Torus.Pencil.Fuse.Arbor
