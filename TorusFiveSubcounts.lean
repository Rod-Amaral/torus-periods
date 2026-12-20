import TorusFiveBand

/-! A multiplicity bound also works when a projection has only one occupied column. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {m : K → ℕ}

theorem isolated (le : ∀ i, m i ≤ 5) (one : ∀ i j, i ≠ j → 0 < m i → m j = 0) :
    Rules m where
  bound := le
  three i j _ ij _ _ x y _ := False.elim ((one i j ij x).not_gt y)
  four i j k l ij ik il _ _ _ x := by rw [one i j ij x,one i k ik x,one i l il x];decide
  two i j _ _ ij _ _ _ _ _ x y _ := False.elim ((one i j ij x).not_gt y)
  midpoint i j _ _ _ ij _ _ _ _ _ _ _ _ _ x y _ _ := False.elim ((one i j ij x).not_gt y)
  single i j _ _ _ ij _ _ _ _ _ _ _ _ _ x y _ _ := False.elim ((one i j ij x).not_gt y)

theorem subcounts (V : View T) (ht : Valid T) (reg : V.regular)
    (le : ∀ i, m i ≤ 5) (sub : ∀ i, m i ≤ (V.col i).card) : Rules m := by
  by_cases e : ∃ i j, i ≠ j ∧ 0 < m i ∧ 0 < m j
  · obtain ⟨i,j,ne,hi,hj⟩ := e
    obtain ⟨x,hx⟩ := card_pos.mp (hi.trans_le (sub i))
    obtain ⟨y,hy⟩ := card_pos.mp (hj.trans_le (sub j))
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    exact minor (V.rules ht reg hx hy (by rw [ex,ey];exact ne)) sub
  apply isolated le
  intro i j ij hi
  exact Nat.eq_zero_of_not_pos fun hj => e ⟨i,j,ij,hi,hj⟩

namespace Band
variable {n : ℕ} (G : Band T n)

def layer : Layer T where
  pts := univ.filter (fun x => (5:ℤ)^(n+1) ∣ ((T x).val:ℤ)-G.a)
  d := n+1
  le := by have := G.le;omega
  a := G.a
  Z x := (((T x).val:ℤ)-G.a)/5^(n+1)
  value := by
    intro x hx
    rw [Int.mul_ediv_cancel' (mem_filter.mp hx).2]
    ring

def view (s z : K) := G.layer.view (j:=1) (w:=1) (by decide)
  (show s.val < 5^1 from ZMod.val_lt s) G.t (5*rep z - rep s*G.t)

theorem included {i k s z : K} (h : G.val i k = s*i+z) :
    G.idx i k ∈ (G.view s z).col i := by
  have E : ((T (G.idx i k)).val:ℤ)-G.a = 5^(n+1)*(5*G.Z i k) := by
    rw [G.code]
    ring
  have hx : G.idx i k ∈ G.layer.pts := mem_filter.mpr ⟨mem_univ _,⟨_,E⟩⟩
  apply G.layer.select (j:=1) (w:=1) (by decide) (show s.val < 5^1 from ZMod.val_lt s)
    G.t (5*rep z - rep s*G.t) hx (q:=rep i+5*rep k)
  · rw [G.loc]
    ring
  · have eq : G.layer.Z (G.idx i k) = 5*G.Z i k := by
      simp only [layer,E,Int.mul_ediv_cancel_left _ (by positivity : (5:ℤ)^(n+1) ≠ 0)]
    have dv := five_dvd (G.Z i k - rep s*rep i-rep z) (by
      unfold val at h
      simp only [Int.cast_sub,Int.cast_mul,cast_rep,h]
      ring)
    obtain ⟨p,hp⟩ := dv
    rw [eq,G.loc]
    refine ⟨p-rep s*rep k,?_⟩
    change 5*G.Z i k - rep s*(G.t+5*(rep i+5*rep k))-(5*rep z-rep s*G.t) = _
    linear_combination 5*hp
  simp [show (5:K) = 0 by decide]

theorem counts (ht : Valid T) (s z : K) (ok : s ≠ 0 ∨ n=2) :
    Rules (fun i => (fiber (G.val i) (s*i+z)).card) := by
  apply subcounts (G.view s z) ht
  · rcases ok with sn|last
    · exact Or.inl ⟨show 0 < 1 by decide,fun h => sn ((ZMod.natCast_zmod_val s).symm.trans
        ((ZMod.natCast_eq_zero_iff _ _).mpr h))⟩
    exact Or.inr (show n+1=3 by omega)
  · intro i
    exact (card_le_card (subset_univ _)).trans (by rw [card_univ,ZMod.card])
  intro i
  rw [← card_image_of_injective _ (G.inj i)]
  apply card_le_card
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  exact G.included (mem_filter.mp hk).2

#print axioms counts
end Band
end Torus.Five.Profile
