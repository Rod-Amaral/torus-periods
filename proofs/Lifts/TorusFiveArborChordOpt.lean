import TorusFiveArborChordCount
namespace Torus.Compression.Repair
open Finset
open scoped Classical
namespace Chord
variable {n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {i j k l:Fin n}
variable {G:Finset (Fin n × Fin n)}
variable {x y z:Idx G} {e:↥G} {L:Idx G→ZMod p}

def owner (G:Finset (Fin n × Fin n)):Idx G→Fin n
  | .inl i=>i
  | .inr e=>e.val.1

def Paintable (G:Finset (Fin n × Fin n)) (W:Finset (Fin n)) (p:ℕ):Prop:=
  ∃c:Fin n→ZMod p,∀e:↥G,e.val.1∈W → e.val.2∈W → c e.val.1≠c e.val.2

theorem deletion (D:p≠q) (H:Ordered G) (K:Big n q) (t:ℕ):
    (∃B:Finset (Idx G),B.card≤t ∧ Lifts q q p 1 0 (fun i:↥(univ \ B)=>point p q G i.val)) ↔
      ∃U:Finset (Fin n),U.card≤t ∧ Paintable G (univ \ U) p:=by
  constructor
  · rintro ⟨B,W,V⟩
    obtain ⟨c,C⟩:=(restrict_iff D H K).mp V
    refine ⟨B.image (owner G),card_image_le.trans W,c,?_⟩
    intro e X Y
    have I:∀i:Idx G,owner G i∈univ \ B.image (owner G) → i∈univ \ B:=by
      intro i A
      exact mem_sdiff.mpr ⟨mem_univ _,fun Q=>(mem_sdiff.mp A).2 (mem_image_of_mem _ Q)⟩
    exact C _ (I _ X) (I _ Y) (I _ X)
  rintro ⟨U,W,c,V⟩
  let B:=U.image (fun i=>(Sum.inl i:Idx G))
  refine ⟨B,card_image_le.trans W,(restrict_iff D H K).mpr ⟨c,?_⟩⟩
  intro e X Y _
  have P (i:Fin n) (Q:Sum.inl i∈univ \ B):i∈univ \ U:=
    mem_sdiff.mpr ⟨mem_univ _,fun T=>(mem_sdiff.mp Q).2 (mem_image_of_mem _ T)⟩
  exact V e (P _ X) (P _ Y)

theorem opt (D:p≠q) (H:Ordered G) (K:Big n q) {t:ℕ} (T:t≤n):
    (∃A:Finset (Idx G),G.card+t≤A.card ∧
        Lifts q q p 1 0 (fun i:↥A=>point p q G i.val)) ↔
      ∃W:Finset (Fin n),t≤W.card ∧ Paintable G W p:=by
  have P (B:Finset (Idx G)):(univ \ B).card=n+G.card-B.card:=by
    simp [card_sdiff_of_subset (subset_univ B),Idx]
  have Q (U:Finset (Fin n)):(univ \ U).card=n-U.card:=by
    simp [card_sdiff_of_subset (subset_univ U)]
  have C {α:Type} [Fintype α] [DecidableEq α] (B:Finset α):univ \ (univ \ B)=B:=by
    ext x
    simp
  constructor
  · rintro ⟨A,M,N⟩
    have B:∃U:Finset (Fin n),U.card≤n-t ∧ Paintable G (univ \ U) p:=by
      apply (deletion D H K (n-t)).mp
      refine ⟨univ \ A,by rw [P];omega,?_⟩
      rw [restrict_iff D H K,C]
      exact (restrict_iff D H K).mp N
    obtain ⟨U,W,Z⟩:=B
    exact ⟨_,by rw [Q];omega,Z⟩
  rintro ⟨U,M,N⟩
  obtain ⟨B,W,Z⟩:=(deletion D H K (n-t)).mpr ⟨univ \ U,by rw [Q];omega,by rwa [C]⟩
  exact ⟨_,by rw [P];omega,Z⟩

end Chord

end Torus.Compression.Repair
