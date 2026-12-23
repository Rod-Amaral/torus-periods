import TorusFiveBinaryColors

/-! A hypothetical full configuration forces a binary section with a constant second digit. -/
namespace Torus.BinaryThree
open Finset Tall
variable {n : ℕ} (B : Board n)

theorem Board.no_shared {s d : Par} {q : K} (mono : ∀ i, B.par i=s → B.z i=q)
    (all : ∀ r, B.active r s d) : False := by
  obtain ⟨b,hb⟩ : ∃ b : H n, low b=d := by
    obtain ⟨v,rfl⟩ := ZMod.intCast_surjective d
    exact ⟨(v:H n),by rw [map_intCast]⟩
  let S := univ.filter (fun i => B.par i=s ∧ B.ray 1 i=b)
  have two (r : K) : 2 ≤ (part S B.r r).card := by
    obtain ⟨i,j,ne,ri,rj,pi,pj,hi,hj⟩ := B.meets (all r) (map_one low) hb
    exact one_lt_card.mpr ⟨i,mem_part.mpr ⟨mem_filter.mpr ⟨mem_univ _,pi,hi⟩,ri⟩,
      j,mem_part.mpr ⟨mem_filter.mpr ⟨mem_univ _,pj,hj⟩,rj⟩,ne⟩
  have large : 6 ≤ S.card := by
    have h := Finset.sum_le_sum (s:=univ) (fun a _ => two a)
    rw [Average.total] at h
    simpa [K,ZMod.card] using h
  let e := (equivFin S).symm
  have cap : HasCap 3 3 S.card := by
    refine ⟨fun i => BinaryCases.Six.shrink (B.f (e i)),?_⟩
    have m (i) := (mem_filter.mp (e i).property).2
    have inj : Function.Injective (fun i => (e i).val) := fun _ _ he => e.injective (Subtype.ext he)
    intro i j k ij ik jk h
    exact B.avoid (inj.ne ij) (inj.ne ik) (inj.ne jk)
      (B.on_ray 1 (m i).1 (m j).1 (m k).1 ((m j).2.trans (m i).2.symm)
        ((m k).2.trans (m i).2.symm))
      (BinaryCases.Six.restore ((mono _ (m j).1).trans (mono _ (m i).1).symm)
        ((mono _ (m k).1).trans (mono _ (m i).1).symm) h)
  have bound := (le_tau (by decide : 0 < 3) cap).trans
    (plane_upper _ (by decide : Nat.Prime 3) (by decide))
  omega

theorem Board.not_all (hn : 0<n) {s : Par} {q : K} (mono : ∀ i, B.par i=s → B.z i=q)
    (all : ∀ r, ∃ d, B.active r s d) : False := by
  choose d ac using all
  obtain ⟨r,t,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt d (by simp [Par,K,ZMod.card])
  apply B.no_shared (d:=d r) mono
  intro u
  by_cases same : d r=d u
  · rw [same];exact ac u
  have diff : r≠u := fun h => same (congrArg d h)
  have high {i j : I n} (ri : B.r i=r) (rj : B.r j=r) (pi : B.par i=s) (pj : B.par j=s)
      (x : B.x i≠B.x j) : B.high i ≠ B.high j := by
    obtain ⟨v,hv,ray⟩ := B.join x ((ac r i ri pi).trans (ac r j rj pj).symm)
    have tag : low (B.ray v i)=d t := (B.bit hv i).trans ((ac r i ri pi).trans eq)
    obtain ⟨k,_,_,rk,_,pk,_,hk,_⟩ := B.meets (ac t) hv tag
    exact B.separate (fun he => x (congrArg B.x he)) (ri.trans rj.symm)
      (by rw [ri,rk];exact ne) ((mono _ pi).trans (mono _ pj).symm)
      (B.on_ray v pi pj pk ray hk)
  obtain ⟨i,j,ri,rj,pi,pj,xi,xj,ij⟩ := B.same_bit hn (ac r) (ac u) diff same mono 0
  obtain ⟨k,l,rk,rl,pk,pl,xk,xl,kl⟩ := B.same_bit hn (ac r) (ac u) diff same mono 1
  have few : ∀ a b c d : K, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c=d := by decide
  exfalso
  exact kl (few _ _ _ _ ij (high ri rk pi pk (by rw [xi,xk];decide))
    (high ri rl pi pl (by rw [xi,xl];decide)) (high rj rk pj pk (by rw [xj,xk];decide))
    (high rj rl pj pl (by rw [xj,xl];decide)))

theorem Board.flat (hn : 0<n) : ∃ r s d, ∀ i, B.r i=r → B.par i=s → B.y i=d := by
  obtain ⟨s,q,mono⟩ := B.common
  by_contra! no
  apply B.not_all hn mono
  intro r
  obtain ⟨g,_,rr,hx,ep,self,share⟩ := B.grid r
  let z (x : H n) := B.y (g (x,s))
  have same {x y : H n} (h : low x=low y) : z x=z y := share x y s h
  have pp (x : H n) : low x=0 ∨ low x=1 :=
    (by decide : ∀ v : Par, v=0 ∨ v=1) _
  have ny : z 0≠z 1 := by
    intro e
    obtain ⟨i,ri,pi,ne⟩ := no r s (z 0)
    apply ne
    have ee := self i ri
    rw [pi] at ee
    rw [← ee]
    rcases pp (B.X i) with h|h
    · exact same (h.trans (map_zero low).symm)
    exact (same (h.trans (map_one low).symm)).trans e.symm
  refine ⟨z 0,?_⟩
  intro i ri pi
  have ee := self i ri
  rw [pi] at ee
  rw [← ee,Board.tag,← B.lowX,hx]
  change z (B.X i) - low (B.X i) = z 0
  rcases pp (B.X i) with h|h
  · rw [same (h.trans (map_zero low).symm),h,sub_zero]
  rw [same (h.trans (map_one low).symm),h]
  exact (by decide : ∀ a b : Par, a≠b → b-1=a) _ _ ny

#print axioms Board.flat
end Torus.BinaryThree
