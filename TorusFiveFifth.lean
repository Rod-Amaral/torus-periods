import TorusFiveFourth

/-! When a cell has a common fourth digit, restrict the fifth
    digit to the positions of that cell. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

def nextTail (c b i k : K) := dropDigit (G.tail i c k) b

theorem suffix2 (p : G.Uniform c i b) (h : G.val i k=c) :
    G.tail i c k=rep b+5*G.nextTail c b i k :=
  Torus.Five.digits (p k h)

def nextSlice (p : G.Uniform c i b) : Slice T 2 (fiber (G.val i) c) where
  le := by decide
  idx := G.idx i
  inj := G.inj i
  Z := G.nextTail c b i
  dx := G.horiz i
  dy := by
    intro k hk l hl
    have e : G.val i k=c := (mem_filter.mp hk).2
    have q : G.val i l=c := (mem_filter.mp hl).2
    rw [G.vert,G.suffix e,G.suffix q,G.suffix2 p e,G.suffix2 p q]
    ring

def Fifth (c b i z : K) := ∀ k, G.val i k=c → (G.nextTail c b i k:K)=z

theorem fifth_at (ht : Valid T) (p : G.Uniform c i b) (nz : 0 < G.mass c i)
    (num : 6 ≤ G.mass c i+(G.slants c).card) : ∃ z, G.Fifth c b i z := by
  obtain ⟨r,hr⟩ := card_pos.mp nz
  have P := (G.nextSlice p).partial_graph ht (G.slant_nz c)
    (fun _ hx _ hs => G.slant_out hs (mem_filter.mp hx).2)
  exact ⟨_,fun k hk => P.fixed num k (mem_filter.mpr ⟨mem_univ _,hk⟩) r hr⟩

def late (c b : K) : Layer T where
  pts := univ.filter (fun x => (125:ℤ) ∣ ((T x).val:ℤ)-(G.a+25*rep c))
  d := 3
  le := le_rfl
  a := (G.a+25*rep c)+125*rep b
  Z x := (((T x).val:ℤ)-(G.a+25*rep c))/125-rep b
  value := by
    intro x hx
    have e : (125:ℤ) ∣ ((T x).val:ℤ)-(G.a+25*rep c) := (mem_filter.mp hx).2
    linear_combination -Int.mul_ediv_cancel' e

theorem at_late (h : G.val i k=c) :
    ((T (G.idx i k)).val:ℤ)-(G.a+25*rep c)=125*G.tail i c k := by
  rw [G.code,G.suffix h]
  ring

#print axioms fifth_at
end Torus.Five.Profile.Band
