import TorusFiveArborOrbitRayRoom

/- Reusing the averaging and transfer proof with a modular large-arc hypothesis. -/
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q k d m n r s : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "P" => ZMod p
variable {S:Finset (XY p)}

def CanEnclose (p e:ℕ):Prop:=
  ∀[Fact (Nat.Prime p)],∀A:Finset (XY p),Arc A → A.card≤p+1 → p+1≤A.card+e →
    ∃B:Finset (XY p),A⊆B ∧ OrbitRay.Closed B

omit [Fact p.Prime] in
theorem compact (e:ℕ) (D:OrbitRay.cutoff (e+1)+e<p+1):CanEnclose p e:=by
  intro inst A H E B
  have K₂:=OrbitRay.cutoff_mono (show p+2-A.card≤e+1 by omega)
  exact OrbitRay.compact_enclose H E (d:=p+2-A.card) (by omega) (by omega)

def Fits (m p d:ℕ):Prop:=d<2*m ∨ CanEnclose p (d/m)

variable [NeZero m]
theorem Multi.fit_enclose (h:Multi m n p d f) (hn:0<n) (large:7≤p) (few:Fits m p d) (wide:Space m p d):
    ∃A:Finset (XY p),OrbitRay.Closed A ∧ ∀c:M,scene p f c⊆A:=by
  rcases few with few|few
  · obtain ⟨A,R,V⟩:=h.enclose hn large few wide
    exact ⟨A,⟨R.arc,R.hi,R.all,R.close⟩,V⟩
  let e:=d/m
  have B:e≤d:=Nat.div_le_self _ _
  have K₁:=h.enough
  obtain ⟨x,H⟩:∃x:M,p+1≤(scene p f x).card+e:=by
    by_contra! no
    have g : ∀ c:M, (stripe f c).card ≤ p-e := by
      intro c
      have := (h.rows c).2.1
      have := no c
      omega
    have s := sum_le_card_nsmul univ (fun c:M => (part univ (base m f) c).card) (p-e) (fun c _ => g c)
    rw [total,card_univ,card_univ,ZMod.card,smul_eq_mul] at s
    have b := h.size
    rw [mul_add,mul_one] at b
    rw [Nat.mul_sub] at s
    have E:=Nat.mul_le_mul_left m (show e≤p by omega)
    have Y:m*e+d%m=d:=Nat.div_add_mod d m
    have J:=Nat.mod_lt d (NeZero.pos m)
    omega
  have E:(scene p f x).card≤p+1:=by rw [(h.rows x).2.1];exact (h.column x).1
  obtain ⟨T,U,V⟩:=few _ (h.rows x).1 E H
  exact ⟨T,V,h.cover_propagate hn wide V U⟩

theorem Multi.fit_shared (h:Multi m n p d f) (hn:0<n) (wide:Space m p d)
    (large:7≤p) (few:Fits m p d) :
    ∃ T:Finset (XY p), p+1≤T.card+d ∧ ∀ c:M, T⊆scene p f c := by
  obtain ⟨W,A,B⟩:=h.fit_enclose hn large few wide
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
theorem Multi.fit_shared_labels (h:Multi m n p d f) (hn:0<n) (wide:Space m p d)
    (large:7≤p) (few:Fits m p d) : Labels m (n) (p+1-d) := by
  obtain ⟨T,L,hs⟩ := h.fit_shared hn wide large few
  apply Labels.mono (t:=T.card) _ (by omega)
  apply all_common (Tree.prime p) h.co f h.cap T rfl
  intro z hz i
  obtain ⟨l,hl,e⟩ := mem_image.mp (hs (i.val:M) hz)
  refine ⟨l,?_,e⟩
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  exact (mem_part.mp hl).2



omit [Fact p.Prime] in
theorem fit_general_labels (hp:p.Prime) (hn:0<n)
    (wide:Space m p d) (co:Nat.Coprime (m*n) (p*p))
    (large:7≤p) (few:Fits m p d) (enough:d+3≤p+1)
    (big:m*(p+1)≤tau (m*p) (n*p)+d) :
    Labels m n (p+1-d) := by
  let _ : Fact p.Prime:=⟨hp⟩
  obtain ⟨f,cap⟩ := tau_spec (Nat.mul_pos (NeZero.pos m) hp.pos) (Nat.mul_pos hn hp.pos)
  have h : Multi m n p d f := ⟨co,by omega,cap,by rw [Fintype.card_fin];exact big,enough⟩
  exact h.fit_shared_labels hn wide large few
end Torus.Near
