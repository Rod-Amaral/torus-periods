import TorusFiveArborPlusSquare
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q k d m n r s : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "P" => ZMod p
variable {S:Finset (XY p)}

variable [NeZero m]
theorem Multi.anchor (h:Multi m n p d f) (hn:0<n) (sq:Squarefree m) (large:7≤p) (few:d<2*m) (wide:Room m p d):
    ∃A:Finset (XY p),Anchor A ∧ ∀c:M,scene p f c⊆A:=by
  obtain ⟨x,H⟩:∃x:M,p≤(scene p f x).card:=by
    by_contra! e
    have g : ∀ c:M, (stripe f c).card ≤ p-1 := by
      intro c
      have := (h.rows c).2.1
      have := e c
      omega
    have s := sum_le_card_nsmul univ (fun c:M => (part univ (base m f) c).card) (p-1) (fun c _ => g c)
    rw [total,card_univ,card_univ,ZMod.card,smul_eq_mul] at s
    have b := h.size
    rw [mul_add,mul_one] at b
    rw [Nat.mul_sub, mul_one] at s
    have E:m≤m*p:=Nat.le_mul_of_pos_right _ (by omega)
    omega
  have E:(scene p f x).card≤p+1:=by rw [(h.rows x).2.1];exact (h.column x).1
  obtain ⟨T,U,V⟩:=anchor_extend large (h.rows x).1 H E
  exact ⟨T,V,h.spread hn sq wide V U⟩

theorem Multi.common (h:Multi m n p d f) (hn:0<n) (sq:Squarefree m) (wide:Room m p d)
    (large:7≤p) (few:d<2*m) :
    ∃ T:Finset (XY p), p+1≤T.card+d ∧ ∀ c:M, T⊆scene p f c := by
  obtain ⟨W,A,B⟩:=h.anchor hn sq large few wide
  let bad (c:M) := W \ scene p f c
  let U := univ.biUnion bad
  have a (c:M) (_:c∈univ) : (bad c).card+(part univ (base m f) c).card = W.card := by
    change (bad c).card+(stripe f c).card=_
    rw [←(h.rows c).2.1]
    exact card_sdiff_add_card_eq_card (B c)
  have e := sum_congr rfl a
  rw [sum_add_distrib,total,card_univ,sum_const,card_univ,ZMod.card,smul_eq_mul] at e
  have b : U.card≤∑ c,(bad c).card := card_biUnion_le
  have g : W.card≤(W \ U).card+U.card := by
    have := card_sdiff_add_card_inter W U
    have := card_le_card (inter_subset_right (s₁:=W) (s₂:=U))
    omega
  have := h.size
  have Y:=Nat.mul_le_mul_left (m-1) A.hi
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at Y
  have:=Nat.le_mul_of_pos_left W.card (NeZero.pos m)
  have:=Nat.le_mul_of_pos_left (p+1) (NeZero.pos m)
  refine ⟨W \ U,by omega,?_⟩
  intro c z hz
  obtain ⟨hw,n⟩ := mem_sdiff.mp hz
  exact Classical.byContradiction fun no => n (mem_biUnion.mpr
    ⟨c,mem_univ _,mem_sdiff.mpr ⟨hw,no⟩⟩)


open Ovals
theorem Multi.common_labels (h:Multi m n p d f) (hn:0<n) (sq:Squarefree m) (wide:Room m p d)
    (large:7≤p) (few:d<2*m) : Labels m (n) (p+1-d) := by
  obtain ⟨T,L,hs⟩ := h.common hn sq wide large few
  apply Labels.mono (t:=T.card) _ (by omega)
  apply all_common (Tree.prime p) h.co f h.cap T rfl
  intro z hz i
  obtain ⟨l,hl,e⟩ := mem_image.mp (hs (i.val:M) hz)
  refine ⟨l,?_,e⟩
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  exact (mem_part.mp hl).2



omit [Fact p.Prime] in
theorem squarefree_labels (hp:p.Prime) (hn:0<n) (sq:Squarefree m)
    (wide:Room m p d) (co:Nat.Coprime (m*n) (p*p))
    (large:7≤p) (few:d<2*m) (enough:d+3≤p+1)
    (big:m*(p+1)≤tau (m*p) (n*p)+d) :
    Labels m n (p+1-d) := by
  let _ : Fact p.Prime:=⟨hp⟩
  obtain ⟨f,cap⟩ := tau_spec (Nat.mul_pos (NeZero.pos m) hp.pos) (Nat.mul_pos hn hp.pos)
  have h : Multi m n p d f := ⟨co,by omega,cap,by rw [Fintype.card_fin];exact big,enough⟩
  exact h.common_labels hn sq wide large few
end Torus.Near
