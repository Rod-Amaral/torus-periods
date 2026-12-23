import TorusFiveWaveWindow
import TorusFiveNeedleImplode
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

variable {i j k:I} {u v:ZMod q} {L M : Option (ZMod p) × ZMod p}

omit [Fintype I] in
theorem tilt {i j:I} (ne:low q (f i)≠low q (f j)) :
    let t := (low q (f i)-low q (f j))⁻¹*(col q (f i)-col q (f j))
    shear t (f j)=shear t (f i) := by
  intro t
  have e : t*(low q (f i)-low q (f j))=col q (f i)-col q (f j) := by
    unfold t
    rw [mul_right_comm,inv_mul_cancel₀ (sub_ne_zero.mpr ne),one_mul]
  unfold shear
  linear_combination e

theorem Board.triad (h:Board q p f) (a:i∈ray f univ L) (b:j∈ray f univ L) (c:k∈ray f univ L)
    (ij:low q (f i)≠low q (f j)) (ik:low q (f i)≠low q (f k)) (jk:low q (f j)≠low q (f k)) :
    (ray f univ L).card ≤ q+1 := by
  by_contra! gt
  have incl : ({i,j,k}:Finset I) ⊆ ray f univ L := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact a
    · exact b
    exact c
  have small : ({i,j,k}:Finset I).card≤q+2 := by
    have := h.odd
    have e := card_insert_le i ({j,k}:Finset I)
    have v := card_insert_le j ({k}:Finset I)
    rw [card_singleton] at v
    omega
  obtain ⟨S,sub,here,cnt⟩ := exists_subsuperset_card_eq incl small (show q+2≤_ from gt)
  let x (r:S) := col q (f r.val)
  let y (r:S) := low q (f r.val)
  apply Needle.ArraySet.impossible (u:=x) (f:=y)
  constructor
  · rw [Fintype.card_coe,cnt]
  · have m {r:I} (hr:r∈({i,j,k}:Finset I)) : low q (f r)∈univ.image y :=
      mem_image.mpr ⟨⟨r,sub hr⟩,mem_univ _,rfl⟩
    exact two_lt_card.mpr ⟨_,m (r:=i) (by simp),_,m (r:=j) (by simp),_,m (r:=k) (by simp),ij,ik,jk⟩
  · intro w r hr s hs eq
    by_contra ne
    have yeq := (mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm
    obtain ⟨t,tL,tne⟩ : ∃ t, t∈ray f univ L ∧ low q (f t)≠y r := by
      by_cases ok : low q (f i)=y r
      · exact ⟨_,b,fun h => ij (ok.trans h.symm)⟩
      exact ⟨_,a,ok⟩
    obtain ⟨d,hd⟩ := slope (i:=t) (j:=r.val) (f:=f) tne
    have es : shear d (f s.val)=shear d (f r.val) := by
      change x s-d*y s=x r-d*y r
      rw [eq,yeq]
    apply h.avoid (i:=r.val) (j:=s.val) (k:=t) (fun e => ne (Subtype.ext e)) ?_ ?_
      (through es hd) (aligned (here r.property) (here s.property) tL)
    · exact fun e => tne (by rw [←e])
    exact fun e => tne (by rw [←e];exact yeq.symm)
  intro r s hs t ht eq
  by_contra st
  have rs := Ne.symm (mem_filter.mp hs).2
  have rt := Ne.symm (mem_filter.mp ht).2
  have e1 : shear (Needle.leanSlope x y r s) (f s.val)=shear (Needle.leanSlope x y r s) (f r.val) :=
    tilt (i:=r.val) (j:=s.val) (f:=f) rs
  rw [eq] at e1
  apply h.avoid (i:=r.val) (j:=s.val) (k:=t.val)
    (fun e => rs (congrArg y (Subtype.ext e))) (fun e => rt (congrArg y (Subtype.ext e)))
    (fun e => st (Subtype.ext e)) (through e1 (tilt (i:=r.val) (j:=t.val) (f:=f) rt))
    (aligned (here r.property) (here s.property) (here t.property))

#print axioms Board.triad
end Torus.Bridge
