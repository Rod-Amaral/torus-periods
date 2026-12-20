import TorusFiveExceptional
import TorusFiveNoSmall

/-! A 3,2 row at a single index. The four remaining rows share both pairs. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → K} {c A : K}

def Special (f : K → K) (c A : K) :=
  (fiber f c).card = 2 ∧ ∀ k, f k=c ∨ f k=c-A

def Pattern (f : K → K → K) (b c A : K) :=
  A ≠ 0 ∧ Special (f b) c A ∧ ∀ i, i ≠ b → Parts (f i) c (c-A) (c+A)

theorem triple_slots (h : Special f c A) :
    ∃ x r : K, r ≠ 0 ∧ f x=c-A ∧ f (x+r)=c-A ∧ f (x-r)=c-A := by
  obtain ⟨a,b,ab,_,_,all⟩ := doubles h.1
  have rest (i : K) (p : i ≠ a ∧ i ≠ b) : f i=c-A :=
    (h.2 i).resolve_left (fun e => (all i e).elim p.1 p.2)
  have pick : ∀ a b : K, a ≠ b → ∃ x r : K, r ≠ 0 ∧ (x≠a ∧ x≠b) ∧
      (x+r≠a ∧ x+r≠b) ∧ (x-r≠a ∧ x-r≠b) := by decide +kernel
  obtain ⟨x,r,nr,p,q,w⟩ := pick _ _ ab
  exact ⟨x,r,nr,rest _ p,rest _ q,rest _ w⟩

namespace Band
variable {T : Data} {n : ℕ} (G : Band T n) {b : K}

theorem positions (ht : Valid T) (h : Pattern G.val b c A) (i : K) :
    ∃ x r : K, r ≠ 0 ∧
      (∀ a : ℤ, a=1 ∨ a= -1 ∨ (i=0 ∧ a=0) → G.val (b+i) (x+a*r)=c-A) ∧
      (i ≠ 0 → G.val (b+i) x=c ∧ ∀ a : ℤ, a=1 ∨ a= -1 → G.val (b+i) (x+2*a*r)=c+A) := by
  by_cases z : i=0
  · subst i
    obtain ⟨x,r,n,p,q,w⟩ := triple_slots h.2.1
    refine ⟨x,r,n,?_,fun e => (e rfl).elim⟩
    intro a ha
    rcases ha with rfl|rfl|⟨_,rfl⟩
    · simpa using q
    · simpa [sub_eq_add_neg] using w
    simpa using p
  have e : b+i ≠ b := by simpa using z
  obtain ⟨x,r,n,p,_,l,u⟩ := symmetry (h.2.2 _ e) (G.clean ht _)
  refine ⟨x,r,n,?_,fun _ => ⟨p,?_⟩⟩
  · intro a ha
    apply (l _).mpr
    rcases ha with rfl|rfl|⟨eq,_⟩
    · left;simp
    · right;simp [sub_eq_add_neg]
    exact (z eq).elim
  intro a ha
  apply (u _).mpr
  rcases ha with rfl|rfl
  · left;simp
  right;simp [sub_eq_add_neg]

theorem fixed_pair (ht : Valid T) {i k l : K} (hk : G.val i l = G.val i k)
    (diff : ∃ a : K, a ≠ G.val i k ∧ ∀ j, ∃ t, G.val j t=a) :
    G.Z i k ≡ G.Z i l [ZMOD 25] := by
  obtain ⟨a,ne,all⟩ := diff
  have reach (s : K) (sn : s ≠ 0) : Outside T (G.idx i k) (n+1) s := by
    let j := i+(a-G.val i k)/s
    have ji : j ≠ i := by unfold j;simpa using div_ne_zero (sub_ne_zero.mpr ne) sn
    obtain ⟨t,he⟩ := all j
    apply G.another (l:=t) ji
    rw [he]
    unfold j
    rw [add_sub_cancel_left,mul_div_cancel₀ _ sn]
    ring
  obtain ⟨u,hu⟩ := five_dvd (G.Z i l-G.Z i k) (by rw [Int.cast_sub];exact sub_eq_zero.mpr hk)
  have dy : ((T (G.idx i l)).val:ℤ)-(T (G.idx i k)).val = 5^(n+1+2)*u := by
    rw [G.vert,hu]
    ring
  obtain ⟨v,hv⟩ := five_dvd u (lock ht (by have := G.le;omega) reach (G.horiz i k l) dy)
  exact Int.modEq_iff_dvd.mpr ⟨v,by omega⟩

theorem fixed (ht : Valid T) (h : Pattern G.val b c A)
    {i k l : K} (hk : G.val i l = G.val i k) : G.Z i k ≡ G.Z i l [ZMOD 25] := by
  apply G.fixed_pair ht hk
  by_cases e : c=G.val i k
  · refine ⟨c-A,by rw [← e];simpa using h.1,?_⟩
    intro j
    by_cases q : j=b
    · obtain ⟨x,_,_,a,_⟩ := triple_slots h.2.1
      exact ⟨x,by rwa [q]⟩
    obtain ⟨x,_,_,a,_⟩ := doubles (h.2.2 _ q).2.2.2.2.1
    exact ⟨x,a⟩
  refine ⟨c,e,?_⟩
  intro j
  by_cases q : j=b
  · obtain ⟨x,_,_,a,_⟩ := doubles h.2.1.1
    exact ⟨x,by rwa [q]⟩
  obtain ⟨x,a,_⟩ := singles (h.2.2 _ q).2.2.2.1
  exact ⟨x,a⟩

#print axioms positions
#print axioms fixed
end Band
end Torus.Five.Profile
