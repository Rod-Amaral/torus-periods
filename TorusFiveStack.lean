import TorusFiveLocked

/-! A group of terminal cells with a common output prefix. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

structure Stack (T : Data) extends Layer T where
  last : d=3
  t : ℤ
  row : K → Finset I
  c : K → K
  incl : ∀ i, row i ⊆ pts
  loc : ∀ i, ∀ x ∈ row i, ∃ k : ℤ, (x.val:ℤ)=t+5*(rep i+5*k)
  code : ∀ i, ∀ x ∈ row i, ∃ w : ℤ, Z x=5*rep (c i)+25*w

namespace Stack
variable (G : Stack T) {i j : K} {x y : I}

def view (s b : K) := G.toLayer.view (j:=1) (w:=1) (by decide)
  (show s.val < 5^1 from ZMod.val_lt s) G.t (5*rep b-rep s*G.t)

theorem sub {s b : K} (e : G.c i = s*i+b) : G.row i ⊆ (G.view s b).col i := by
  intro x hx
  obtain ⟨k,hk⟩ := G.loc i x hx
  obtain ⟨w,hw⟩ := G.code i x hx
  obtain ⟨p,hp⟩ := five_dvd (rep (G.c i)-rep s*rep i-rep b) (by
    simp only [Int.cast_sub,Int.cast_mul,cast_rep,e]
    ring)
  apply G.toLayer.select (j:=1) (w:=1) (by decide) (show s.val < 5^1 from ZMod.val_lt s)
    G.t (5*rep b - rep s*G.t) (G.incl i hx) (q:=rep i+5*k)
  · rw [hk];ring
  · rw [hk,hw]
    refine ⟨w+p-rep s*k,?_⟩
    change 5*rep (G.c i)+25*w - rep s*(G.t+5*(rep i+5*k))-(5*rep b-rep s*G.t) = _
    linear_combination 5*hp
  simp [show (5:K) = 0 by decide]

theorem cross (ji : j ≠ i) (hx : x ∈ G.row i) (hy : y ∈ G.row j) :
    Outside T x 3 (sec G.c i j) := by
  obtain ⟨k,hk⟩ := G.loc i x hx
  obtain ⟨l,hl⟩ := G.loc j y hy
  obtain ⟨v,hv⟩ := G.code i x hx
  obtain ⟨w,hw⟩ := G.code j y hy
  let u := rep j-rep i+5*(l-k)
  have ue : (u:K) = j-i := by simp [u,show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := by rw [ue];exact sub_ne_zero.mpr ji
  have dx : (y.val:ℤ)-x.val = (5:ℤ)^1*u := by
    rw [hl,hk]
    unfold u
    ring
  apply cover (j:=1) (y:=y) _ dx (v:=rep (G.c j)-rep (G.c i)+5*(w-v)) _ un
  · simp [ue,sec,div_mul_cancel₀ _ (sub_ne_zero.mpr ji),show (5:K) = 0 by decide]
  · rw [dx]
    rintro ⟨r,hr⟩
    exact un ((ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mpr ⟨r,by norm_num at hr;omega⟩)
  rw [G.value _ (G.incl j hy),G.value _ (G.incl i hx),G.last,hv,hw]
  ring

theorem dirs (ht : Valid T) (size : ∀ j, 3 ≤ (G.row j).card) (i : K) :
    Set.InjOn (sec G.c i) (rest i) := by
  intro j hj k hk e
  have ji := mem_rest.mp hj
  have ki := mem_rest.mp hk
  let s := sec G.c i j
  let b := G.c i-s*i
  have through (r : K) (ri : r ≠ i) (p : sec G.c i r=s) : G.c r = s*r+b := by
    have q : s*(r-i) = G.c r-G.c i := by rw [← p,sec,div_mul_cancel₀ _ (sub_ne_zero.mpr ri)]
    unfold b
    linear_combination -q
  let m := fun r => ((G.view s b).col r).card
  have big (r : K) (hr : G.c r=s*r+b) : 3 ≤ m r := (size _).trans (card_le_card (G.sub hr))
  have a := big i (by unfold b;ring)
  have c := big j (through _ ji rfl)
  have d := big k (through _ ki e.symm)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) a)
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) c)
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  have rules : Rules m := (G.view s b).rules ht (Or.inr G.last) hx hy
    (by rw [ex,ey];exact ji.symm)
  by_contra jk
  have := rules.three i j k ji.symm ki.symm jk (by omega) (by omega) (by omega)
  omega

#print axioms dirs
end Stack
end Torus.Five.Profile
