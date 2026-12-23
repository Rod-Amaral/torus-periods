import TorusFiveArborLevel
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem Level.good (H:Level z B C p) (h:K): GoodStart (counts z h p 2):=by
  constructor
  · intro i u W
    have V:ActiveAt z h i (augment p 2 u) 1:=(active _ _ _ _ 1).mpr W
    have T (r:K) (N:r≠0):beam (counts z h p 2) i u r≤9:=by
      have A:=creditAt H.site.state (by have:=H.high;omega) V r (.inl N)
      rw [H.base.charge _ _ _ _ N,H.fixed _ (by decide) N] at A
      omega
    exact ⟨T 1 (by decide),T 2 (by decide)⟩
  intro u i N
  have V:=H.rows h u i
  rw [N] at V
  exact Bool.noConfusion (show false=true from V)

theorem Level.shapes7 (H:Level z B C p) (h:K):
    Recorded (counts z h p 2):=by
  have W:=H.good h
  have T (i:K):Listed (counts z h p 2 i):=
    choices H.site.state (Nat.zero_le B) (first_blocks H.site.ok.lip h i p) (H.base h i)
  obtain ⟨a,b,A⟩:=T 0
  obtain ⟨c,d,C⟩:=T 1
  obtain ⟨e,f,F⟩:=T 2
  have J:counts z h p 2=panel a b c d e f:=by
    funext j u
    rcases digits j with rfl|rfl|rfl
    · exact A u
    · exact C u
    exact F u
  rw [J] at W ⊢
  exact seven_shapes a b c d e f W



theorem Level.sizes (H:Level z B C p) (h u:K):
    Wing.strip z h p 2 u=3*unitsFor (design z p h u):=by
  rw [←total_strip]
  exact (H.shapes7 h).2 u

theorem Level.far (H:Level z B C p) (h u r:K):
    farther z h (augment p 2 u) 2 r=3*beam (populations (design z p)) h u r:=by
  unfold farther Wing.strip
  have P (g s:K):bulk z g (augment (augment p 2 u) 2 s) 3=Wing.strip z g p 2 (u+s):=
    sum_congr rfl fun i _=>hits_eq _ _ _ _ (aug_plus p 2 u s)
  rw [P,P,H.sizes,H.sizes,←mul_add,←sub_eq_add_neg]
  rfl



#print axioms Level.far

end Torus.Pencil.Fuse.Arbor
