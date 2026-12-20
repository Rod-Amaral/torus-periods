import TorusFiveApart

/-! Project the entries of a specified third digit onto the next two digits. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {i j k c s z : K}

namespace Band
variable (G : Band T 0)

def higher (c : K) : Layer T where
  pts := univ.filter (fun x => (25:ℤ) ∣ ((T x).val:ℤ)-G.a)
  d := 2
  le := by decide
  a := G.a+25*rep c
  Z x := (((T x).val:ℤ)-G.a)/25-rep c
  value := by
    intro x hx
    have e : (25:ℤ) ∣ ((T x).val:ℤ)-G.a := (mem_filter.mp hx).2
    linear_combination -Int.mul_ediv_cancel' e

theorem enters (c i k : K) : G.idx i k ∈ (G.higher c).pts :=
  mem_filter.mpr ⟨mem_univ _,⟨G.Z i k,by rw [G.code];ring⟩⟩

theorem val_high (c i k : K) : (G.higher c).Z (G.idx i k) = G.Z i k-rep c := by
  change (((T (G.idx i k)).val:ℤ)-G.a)/25-rep c = _
  rw [G.code,add_sub_cancel_left]
  exact congrArg (fun r : ℤ => r-rep c) (Int.mul_ediv_cancel_left _ (by decide : (25:ℤ) ≠ 0))

def internal (c s z : K) := (G.higher c).view (j:=1) (w:=1) (by decide)
  (show s.val < 5^1 from ZMod.val_lt s) G.t (5*rep z - rep s*G.t)

theorem member_int {v : ℤ} (e : G.Z i k=rep c+5*v) (h : (v:K)=s*i+z) :
    G.idx i k ∈ (G.internal c s z).col i := by
  apply (G.higher c).select (j:=1) (w:=1) (by decide) (show s.val < 5^1 from ZMod.val_lt s)
    G.t (5*rep z-rep s*G.t) (G.enters c i k) (q:=rep i+5*rep k)
  · rw [G.loc];ring
  · obtain ⟨p,hp⟩ := five_dvd (v-rep s*rep i-rep z) (by
      simp only [Int.cast_sub,Int.cast_mul,cast_rep,h]
      ring)
    rw [G.val_high,G.loc,e]
    refine ⟨p-rep s*rep k,?_⟩
    change rep c+5*v-rep c - rep s*(G.t+5*(rep i+5*rep k))-(5*rep z-rep s*G.t) = _
    linear_combination 5*hp
  simp [show (5:K) = 0 by decide]

end Band

namespace Stable
variable {G : Band T 0} (P : Stable G)

def restZ (i k : K) := rep (P.B i)+5*rep (P.C i)+25*P.D i k

theorem split (i k : K) : G.Z i k = rep (G.A i)+5*P.restZ i k := by
  rw [P.eq,restZ]
  ring

@[simp] theorem cast_restZ (i k : K) : (P.restZ i k:K) = P.B i := by
  simp [restZ,show (5:K) = 0 by decide,show (25:K) = 0 by decide]

theorem internal_size (h : G.A i=c) (e : P.B i=s*i+z) :
    5 ≤ ((G.internal c s z).col i).card := by
  have sub : univ.image (G.idx i) ⊆ (G.internal c s z).col i := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact G.member_int (v:=P.restZ i k) (by rw [P.split,h]) (by rw [P.cast_restZ,e])
  simpa only [card_image_of_injective _ (G.inj i),card_univ,ZMod.card] using card_le_card sub

#print axioms internal_size
end Stable
end Torus.Five.Profile
