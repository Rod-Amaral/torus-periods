import TorusFiveWingTwins
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem first_blocks (lip:Lip 3 z) (h i:K) (p:ℤ):blocks (arr z h i p 0):=by
  intro j u
  by_cases G:arr z h i p 0 j u=0
  · exact .inl G
  obtain ⟨k,B⟩:=card_pos.mp (Nat.pos_of_ne_zero G)
  have D:= (mem_filter.mp B).2
  have E:part z h i p 0 j u=univ:=by
    apply eq_univ_of_forall
    intro l
    refine mem_filter.mpr ⟨mem_univ _,Int.ModEq.trans ?_ D⟩
    apply Int.modEq_iff_dvd.mpr
    apply lip
    refine ⟨(k.val:ℤ)-l.val,?_⟩
    simp only [addr,dx]
    norm_num
    ring
  right
  rw [arr,E,card_univ,ZMod.card]

def Scarce (M:Map') : Prop :=
  (space M 6 9 ∨ space M 9 6) ∧ span M 1≤9 ∧ span M 2≤9
instance (M:Map'):Decidable (Scarce M):=by unfold Scarce;infer_instance

def only (M:Map') : Prop:=(∀i:K,M i 0=9) ∨ ∀i:K,M i 0=6 ∧ 0<beam M i 0 1 ∧ 0<beam M i 0 2
instance (M:Map'):Decidable (only M):=by unfold only;infer_instance

def panel (a b c d e f:K):Map':=fun i=>if i=0 then duo a b else if i=1 then duo c d else duo e f

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
theorem panel_case : ∀a b c d e f:K,Scarce (panel a b c d e f) → only (panel a b c d e f):=by
  decide +kernel

theorem panel_rule (H:∀i,Listed (M i)) (B:Scarce M):only M:=by
  obtain ⟨a,b,A⟩:=H 0
  obtain ⟨c,d,C⟩:=H 1
  obtain ⟨e,f,E⟩:=H 2
  have J:M=panel a b c d e f:=by
    funext j u
    rcases digits j with rfl|rfl|rfl
    · exact A u
    · exact C u
    exact E u
  rw [J] at B ⊢
  exact panel_case a b c d e f B

theorem total_strip (z:ℕ→ℤ) (h:K) (p:ℤ) (d:ℕ) (u:K):
    span (counts z h p d) u=strip z h p d u:=by
  unfold strip bulk
  rw [sum3 _ 0,zero_add,show (0:K)-1=2 by decide]
  rfl

theorem limited_at (cap:FitsSlots 3 4 4 z)
    (H:∀i:K,hits z h i p 2=9) (X:strip z h p 2 1≤9) (Y:strip z h p 2 2≤9)
    (F:9≤farther z h p 1 1 ∨ 9≤farther z h p 1 2):
    (∀i:K,hits z h i p 3=9) ∨ ∀i:K,hits z h i p 3=6 ∧
      0<outside z h i p 1 1 ∧ 0<outside z h i p 1 2:=by
  have L (i:K):Listed (counts z h p 2 i):=
    listed cap (by decide:0≤4) (first_blocks cap.lip h i p) (H i)
  have D (i u:K) (E:0<counts z h p 2 i u) (r:K) (N:r≠0):
      farther z h p 1 r+3*beam (counts z h p 2) i u r≤27:=by
    have V:ActiveAt z h i (augment p 2 u) 1:=(active _ _ _ _ 1).mpr E
    rw [←at_digit z h i p 1 u r]
    exact (Nat.le_add_right _ _).trans (cover_cost cap (by decide) V r (.inl N))
  have U:Scarce (counts z h p 2):=by
    refine ⟨?_,by rwa [total_strip],by rwa [total_strip]⟩
    rcases F with F|F
    · left
      intro i u E
      have:=D i u E 1 (by decide)
      have:=D i u E 2 (by decide)
      omega
    right
    intro i u E
    have:=D i u E 1 (by decide)
    have:=D i u E 2 (by decide)
    omega
  have T:=panel_rule L U
  rcases T with T|T
  · left;simpa only [counts,zero_tag] using T
  right
  intro i
  obtain ⟨A,B,C⟩:=T i
  have P:=at_digit z h i p 1 0 1
  have Q:=at_digit z h i p 1 0 2
  simp [augment] at P Q
  exact ⟨by simpa only [counts,zero_tag] using A,by omega,by omega⟩

#print axioms limited_at

end Torus.Pencil.Fuse.Wing
