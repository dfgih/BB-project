# Machines

All strings start in A on a two-sided zero tape. The hash is over the string alone, without a line ending. A range or repeated budget uses the same table; it is not a separate construction. S is runtime and Sigma is the final nonzero-cell count. See [Results](RESULTS.md), [Sources](SOURCES.md), and [verification coverage](VERIFICATION.md).

<a id="machine-7bb782d0"></a>

## 3×6

`7bb782d086a444f865d01f86065c80b0114222e9a1a650571170ff1f6269c966`

3 states, 6 symbols, 17 working transitions. Halts by entering Z.

```text
5LC3LB5LA2RA4LB4LA_1RZ3RB1LC2RA3RC4RA_3RB1LB3LC2RC4LC2RA
```

3×6: $t\ge\sigma>f_{\omega+1}^{[4]}(f_\omega(30))$.

[Ordinary proof](families/arithmetic/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-9a0e635e"></a>

## 3×7

`9a0e635e3949ce09d47b44a0dd3bc32240d1fd0633d4605e3b7503ee4b990f0f`

3 states, 7 symbols, 20 working transitions. Halts by entering Z.

```text
4RC3LB5LA2RA4LB6LA4LC_4LC3RB1LC2RA6RB3LB1LB_3RB1LB3LC2RC5LC4LC1RZ
```

3×7: $t\ge\sigma>f_{\omega+2}^{[2]}(f_\omega^{[3]}(124))$.

[Ordinary proof](families/arithmetic/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-0936ba80"></a>

## 4×5

`0936ba80c238f43884e6aa596735ade5286f1bc8fa32315d17dbef547d1b251c`

4 states, 5 symbols, 19 working transitions. Halts by entering Z.

```text
4LD1RZ3LA3LC2LA_2LD4LC1RB3LD1LB_0LD2LC1RC3LC2LB_2RD0LC1RB2RA3RA
```

4×5: $t\ge\sigma>f_{\omega+2}(f_\omega^{[6]}(2\uparrow^{11} 5))$.

[Ordinary proof](families/arithmetic/proof.md). Whole-machine Lean theorem; consult the coverage table for which growth bounds are formalized.

<a id="machine-4102250f"></a>

## 5×3

`4102250f0849a33295a4ee9b0fc64c9cb17a38023dc21ce277011c6d6775de94`

5 states, 3 symbols, 14 working transitions. Halts by entering Z.

```text
1RE2LE1RZ_2RB0LD1RC_2LB1LE1RC_0LB2LD1RD_2LC0LA2LE
```

5×3: $t\ge\sigma>f_\omega^{[5]}(2\uparrow^{7} 7)$.

[Ordinary proof](families/arithmetic/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-e67736ae"></a>

## 5×4

`e67736aeb89eabd446c38210599720fe28ea0198aecb07c5e5aceabf5a747ccd`

5 states, 4 symbols, 19 working transitions. Halts by entering Z.

```text
1LE1RZ3LA3LC_2LD3RC1RB3LD_0LD2LC1RC3LC_2RD0LC1RB2RA_3RB1LD2LE2LA
```

5×4: $t\ge\sigma>f_{\omega+2}^{[2]}(f_\omega^{[4]}(28))$.

[Ordinary proof](families/arithmetic/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-01212f33"></a>

## 5×5

`01212f33aadd6775adcb7c2a7d4b9d39fcab042f8f896d3601175ef0e3763b55`

5 states, 5 symbols, 24 working transitions. Halts by entering Z.

```text
3LD3LB1RZ2RA4LB_2RD3RB1LC2RA3LE_3RB1LB3LC2RC4LC_0LE3RD4LE4LC3LE_1RB0LD0RE1LE2LA
```

5×5: $t\ge\sigma>2\,f_{\omega\cdot 4+6}(6)$.

[Ordinary proof](families/columns/proof.md). Whole-machine Lean theorem; consult the coverage table for which growth bounds are formalized.

<a id="machine-e8a642a3"></a>

## 5×6

`e8a642a30ab878c66297cf007145132f1ca463b7a834a340e9fa6b3ded733460`

5 states, 6 symbols, 29 working transitions. Halts by entering Z.

```text
3RE4LA5LA0RB4LA1RE_2RD5LC5RB3LC4RB2RB_3RE4RB5LC1LC4LC5RE_3LA4LA5RC3LA4RD2RD_2LB0LC1RZ1LE5RD0RB
```

5×6: $t\ge\sigma>F_{\varphi_{14}(0)}(10^{10})+100$.

[Ordinary proof](families/weighted/proof.md). Lean result depends on a stated finite-path premise; it is not an unconditional whole-machine Lean proof.

<a id="machine-24c1a15d"></a>

## 5×7

`24c1a15d584e6cacb0606f48a76a19efaa13a305698f6b25679418abf64dd02b`

5 states, 7 symbols, 33 working transitions. Halts by entering Z.

```text
0RE5LA5RB1LA3RE4LA6RE_1RC5LA---3LA5RB1RB1LD_3LD4LD6RD3LD5RC1RC3RE_0RA5LD4LD4RB3RE4LD2RE_4LC2LB0LA1LE6RC4RB1RZ
```

5×7: $t\ge\sigma>F_{\varphi_{23}(0)}(10^{10})+100$.

[Ordinary proof](families/weighted/proof.md). Lean result depends on a stated finite-path premise; it is not an unconditional whole-machine Lean proof.

<a id="machine-5388924d"></a>

## 6×4

`5388924d8a3784059a333ec197e970f01d873b42c9f35b55d41fe590894357b3`

6 states, 4 symbols, 23 working transitions. Halts by entering Z.

```text
1LD3LE1RZ1RA_2LF0RA1RB3LF_0LF2LC1RC1RD_1RD2RA3LC3RA_3RF2LE0LE3LE_2RF0LC1RB2LE
```

6×4: $\sigma>f_{\omega\cdot 2}^{[4]}(12)$.

[Ordinary proof](families/four-symbol/proof.md). Whole-machine Lean theorem; consult the coverage table for which growth bounds are formalized.

<a id="machine-dca60b73"></a>

## 6×4

`dca60b734fd10805e913c1c35883266a598bc02a8617d65160eae97159eaa77f`

6 states, 4 symbols, 22 working transitions. Halts by entering Z.

```text
1LD1RZ0RE1RZ_2LF0RA1RB3LF_0LF2LC1RC1RD_1RD2RA3LC3LE_3RF0LE0LE3RA_2RF0LC1RB2LE
```

6×4: $t>f_{\omega\cdot 3}(12),\quad \sigma=5$.

[Ordinary proof](families/four-symbol/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-c7d81803"></a>

## 6×5

`c7d8180363e645628c6e0e90fb57f33795ef69be61e113c373b833842dfeddf4`

6 states, 5 symbols, 29 working transitions. Halts by entering Z.

```text
2LF2RB2RE1LA1RZ_4RC2LF4RB3LF1RB_3LD4LD4RC3LD1RC_1RE4LD4LD3RB2LD_0RF0LA3RB1LE0RC_4RA4LF4LA3RE2LF
```

6×5: $t\ge\sigma>F_{\varphi_4(0)}(10^{10})+100$.

[Ordinary proof](families/weighted/proof.md). Lean result depends on a stated finite-path premise; it is not an unconditional whole-machine Lean proof.

<a id="machine-47fe046b"></a>

## 6×6

`47fe046b48ac6eaee71441c11d5c01602401e6727cd001391f968ee8dd1b8a3e`

6 states, 6 symbols, 35 working transitions. Halts by entering Z.

```text
2LB3LA1RC0RD2RA1RZ_4RD5LC2LD3LC5RB4RB_3RF1RF5RB1LC5LC4LC_3LE4LE2RA3LE5RD4RD_3RF2RF4LE0RB5LE4LE_1LA4RC0LC1LF1RD0RB
```

6×6: $t\ge\sigma>F_{\varphi_\omega(0)+1}(F_{\varphi_\omega(0)}^{[2]}(58))+100$.

[Ordinary proof](families/weighted/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-da31a967"></a>

## 6×7

`da31a967acc689d2961571afd70ff4b5d2be32ed66680cc5f728f670848d81d0`

6 states, 7 symbols, 41 working transitions. Halts by entering Z.

```text
2RC2RA2LF1LA1RD1RC6LB_4LB5RB1RZ0RC1RB6RD5RB_5LF5LF5RD3LF4RC5RC1RD_3LE4LE3LE3LE4RD5RD2RF_2RB2RA4LE1RC4LE5LE6RA_3RB3RA4RC1LF4LF5LF6RD
```

6×7: $t\ge\sigma>F_{\varphi_\omega(0)+2}(F_{\varphi_5(0)}(10^{10}))$.

[Ordinary proof](families/higher/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-6d5622d1"></a>

## 7×4

`6d5622d1106295e6cd144cbe584d69f42ebde6f2645238d589ecfbef0f2c3551`

7 states, 4 symbols, 25 working transitions. Halts by entering Z.

```text
1LD1RZ0RE3RG_2LF0RA1RB3LF_0LF2LC1RC1RD_1RD2RA3LC3LE_3RF0LE0LE3RA_2RF0LC1RB2LE_2RG1RG1RZ1RZ
```

7×4: $t\ge\sigma>f_{\omega\cdot 3}(21)$.

[Ordinary proof](families/four-symbol/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-f125f1bf"></a>

## 7×5

`f125f1bf5ec24a6796f65c6e10a4af0b97f0f514a63198bec9a484b53ae1da58`

7 states, 5 symbols, 29 working transitions. Halts by entering Z.

```text
2LF2RB2RE1LA1RZ_4RC2LF4RB3LF1RB_3LD4LD4RC3LD1RC_1RE4LD4LD3RB2LD_0RF0LA3RB1LE0RC_4RA4LF4LA3RE2LF_---------------
```

This adds unused states to [c7d81803](#machine-c7d81803); its run is unchanged.

7×5: $t\ge\sigma>F_{\varphi_4(0)}(10^{10})+100$.

[Ordinary proof](families/weighted/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-5726df2f"></a>

## 7×6

`5726df2fc78dc2b37fbed55eff6af1a1d55bd092d7183b92b5c13207acb79518`

7 states, 6 symbols, 41 working transitions. Halts by entering Z.

```text
2LB1RA1LB3RA0RB1RZ_5RA4RB2RD4RA3LB0RD_5LD5LD5RE3LD4RC5RC_0RE3RG4RC1LD4LD5LD_3LF4LF3LF3LF4RE5RE_0RG2RG4LF1RC4LF5LF_2LA2RG2LD1LG1RE1RC
```

7×6: $t\ge\sigma>F_{\varphi_\omega(0)+2}(F_{\varphi_{11}(0)}(10^{10}))$.

[Ordinary proof](families/higher/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-a3291494"></a>

## 7×7

`a32914940db77f7b78c6df8ee6bfb5d1aaa9eeaeacc8e3b39c789841e8d25d5c`

7 states, 7 symbols, 48 working transitions. Halts by entering Z.

```text
5RD3RB2LE1LA1RF1RD1LB_4LG2RB2RC6RG1RZ0RB3RC_6LC5RC5LG4LG6RC1LC6LB_5LE5LE5RF3LE4RD5RD6LE_4RB3RA4RD1LE4LE5LE6RF_3LG4LG3LG3LG4RF5RF6LG_3RC2RA4LG1RD4LG5LG6RA
```

7×7: $t\ge\sigma>F_{\varphi_\omega(0)+\omega+1}^{[F_{\varphi_3(0)}(10^{10})]}(10^{10})$.

[Ordinary proof](families/higher/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-30b97161"></a>

## BBi 18

`30b9716194976e21f2c5e3b011e70d186921684c6701c2b5b7b257512ae7a4e6`

5 states, 5 symbols, 18 working transitions. Halts on a missing transition.

```text
2RC1LB1RA---2LB_3RE4LC4LB------_2RE2LC1RC1RD4LB_------1LC---1RD_1LD2LB1RA---2RE
```

BBi 18: $t\ge\sigma>2\,f_{\omega+21}(4)$.

[Ordinary proof](families/columns/proof.md). Whole-machine Lean theorem; consult the coverage table for which growth bounds are formalized.

<a id="machine-3fb5b146"></a>

## BBi 19

`3fb5b1462b2ceff1fb00807140fd7d2816172bea634ac4ea466a8b9c4082ccf6`

5 states, 6 symbols, 19 working transitions. Halts on a missing transition.

```text
4RC3LB---2RA4LB---_1LC3RB1LC2RA3LE---_3RB1LB3LC2RC4LC2RD_---3RD---4LC------_5RB------1LE------
```

BBi 19: $t\ge\sigma>f_{\omega\cdot 2}(2\uparrow^{23} 4)$.

[Ordinary proof](families/columns/proof.md). Whole-machine Lean theorem; consult the coverage table for which growth bounds are formalized.

<a id="machine-d6f11a4c"></a>

## BBi 20

`d6f11a4cb8a12e044f9d8d649f7f17a496c4498780eee3db9187b89198fe6c89`

6 states, 5 symbols, 20 working transitions. Halts on a missing transition.

```text
3RE---4LA2LD---_3RA4LC---------_2RE2LC1RC1RD4LB_2LF---0LC---1RD_2LA---1RF---2RE_0LB4LF1RF---2LB
```

BBi 20: $t\ge\sigma>2\,f_{\omega\cdot 2+1}^{[2]}(4)$.

[Ordinary proof](families/columns/proof.md). Whole-machine Lean theorem; consult the coverage table for which growth bounds are formalized.

<a id="machine-a644466a"></a>

## BBi 21

`a644466acb77062d62d922720eec4439c01e901d5826692e82c3a8c00289700e`

6 states, 6 symbols, 21 working transitions. Halts on a missing transition.

```text
4LC------5LB4LB1RA_---3LC------------_2RE5LC1RD1RC5LF4LC_---------3LB1RA1RD_3RE---3LE2RE5LE1RA_0LE3LF------------
```

BBi 21: $t\ge\sigma>2\,f_{\omega\cdot 3}(f_{\omega+2}(4))$.

[Ordinary proof](families/columns/proof.md). Whole-machine Lean theorem; consult the coverage table for which growth bounds are formalized.

<a id="machine-657a23b8"></a>

## BBi 22

`657a23b83a9f6f8e22b56e2d1f4e0d0c958b237864e01b84d579d7c81ae459d4`

6 states, 5 symbols, 22 working transitions. Halts on a missing transition.

```text
2RC1LB1RA---2LB_3RE4LC4LB------_2RE2LC1RC1RD4LB_---2LF1LC---1RD_1LD2LB1RA3RE2RE_3LB4LF---------
```

BBi 22: $t\ge\sigma>2\,f_{\omega\cdot 3}(f_{\omega+21}(4))$.

[Ordinary proof](families/columns/proof.md). Whole-machine Lean theorem; consult the coverage table for which growth bounds are formalized.

<a id="machine-7016f25f"></a>

## BBi 23

`7016f25f833fbf15ad05da5cab9b5a7ce93c049464a93cb0679be2432b21ba52`

5 states, 6 symbols, 23 working transitions. Halts on a missing transition.

```text
3RB1LB3LA2RA4LA2RD_3RD3RB1LA2RC3LE5RB_3LA3LB---2RC4LB---_5RC3RD---4LA3LE---_5RB---5LE1LE------
```

BBi 23: $t\ge\sigma>f_{\omega\cdot 3}(f_{\omega+34}(f_\omega(2\uparrow^{31} 4)))$.

[Ordinary proof](families/columns/proof.md). Whole-machine Lean theorem; consult the coverage table for which growth bounds are formalized.

<a id="machine-d4e07457"></a>

## BBi 24

`d4e07457141aa6d0bd71a93decf1da44fb0cf3ff759f3943f96ec6396a192f06`

5 states, 6 symbols, 24 working transitions. Halts on a missing transition.

```text
4LD5RA4RA1LE3LA4LB_0LC1RA3RC---3LB1RC_0LD5RC4RC2LD4RA---_1RD1LB---4RB2LD1LD_---5RB------2LE1LE
```

BBi 24: $t\ge\sigma>F_{\varepsilon_0}(F_{\omega^{\omega^{\omega^{\omega}}}}(10^{10}))$.

[Ordinary proof](families/forests/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-380aa377"></a>

## BBi 25

`380aa3778f399b0f31bb244a7537f0ee13b91d36a5818748c45cad7745084a5a`

5 states, 6 symbols, 25 working transitions. Halts on a missing transition.

```text
4RE5RB------2LA1LA_---1RE3RC---3LB1RC_0LD5RC4RC2LD4RE---_2RC1LB1RD4RB2LD1LD_4LD5RE4RE1LA3LE4LB
```

BBi 25: $t\ge\sigma>F_{\varepsilon_0}^{[2]}(F_{\omega^{\omega^{\omega}}}(10^{10}))$.

[Ordinary proof](families/forests/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-ceb50936"></a>

## BBi 26–27

`ceb5093685163157c6932c7210e075f9a7ffcccb9aa46d28ab3391a8fba79b05`

6 states, 6 symbols, 26 working transitions. Halts on a missing transition.

```text
5RF---------------_---1RF3RC---3LB1RC_2LD5RC4RC2LD4RF---_1RD1LB1RD4RB2LD1LD_4RF5RB------2LE1LE_4LD5RF4RF1LE3LF4LB
```

BBi 26–27: $t\ge\sigma>F_{\varepsilon_0+1}(\lfloor F_{T_{12}}(10^{10})/2\rfloor)$.

[Ordinary proof](families/forests/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-62642605"></a>

## BBi 28

`62642605d454a63ddeabc0c9d12788e1755de6b698634c92bc5de429cdbc3eba`

5 states, 7 symbols, 28 working transitions. Halts on a missing transition.

```text
5RB3RE4LA1RB2RE5LA4LA_5RD5LC---3LC6RB5RB---_4RA3RE6RB1LC4RE5LC4LC_3LA4LA---3LA6RD5RD---_------0LC1LE4RD1RB---
```

BBi 28: $t\ge\sigma>F_{\varphi_5(0)}(10^{10})+100$.

[Ordinary proof](families/weighted/proof.md). Lean result depends on a stated finite-path premise; it is not an unconditional whole-machine Lean proof.

<a id="machine-9c9c94d7"></a>

## BBi 29–30

`9c9c94d748b11ff46f2b4c1c384dbf491f28b4fcf832be3e182b34b9ba28ede3`

5 states, 6 symbols, 29 working transitions. Halts on a missing transition.

```text
3RE4LA5LA0RB4LA1RE_2RD5LC5RB3LC4RB2RB_3RE4RB5LC1LC4LC5RE_3LA4LA5RC3LA4RD2RD_2LB0LC---1LE5RD0RB
```

BBi 29–30: $t\ge\sigma>F_{\varphi_{14}(0)}(10^{10})+100$.

[Ordinary proof](families/weighted/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-da18dff6"></a>

## BBi 31

`da18dff6a00875f30dc9fcf3887d9d2bdade57fc3be877297ea67079a20b3aa3`

6 states, 7 symbols, 31 working transitions. Halts on a missing transition.

```text
6RC5LB---3LB5RA6RA---_0RE3RE5RA1LB4RE4LB5LB_3LD4LD---3LD5RC6RC---_2RB3RE4LD1RA2RE4LD5LD_4LF6RA0LB1LE4RC1RA---_------------3RE------
```

BBi 31: $t\ge\sigma>F_{\varphi_{118}(0)}(10^{10})+100$.

[Ordinary proof](families/weighted/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-1b5399ed"></a>

## BBi 32

`1b5399ed062c8bfc90fec2ffb120a3015b642748cde51e6e9dfc47afc1030a78`

6 states, 7 symbols, 32 working transitions. Halts on a missing transition.

```text
5RC5LB---3LB6RA5RA---_3RE1RE6RA1LB---5LB4LB_3LD4LD---3LD6RC5RC---_3RE---4LD0RA2RE5LD4LD_1LF5RB0LB1LE4RC0RA---_2RB3LF---0RC---2RF---
```

BBi 32: $t\ge\sigma>F_{\varphi_\omega(0)}^{[2]}(140)+100$.

[Ordinary proof](families/weighted/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-5e626ecc"></a>

## BBi 33

`5e626eccbaa99db478c5b906b23e38f9f985726a537401d075674d912d8cf96a`

6 states, 7 symbols, 33 working transitions. Halts on a missing transition.

```text
3LD4LD---3LD6RA5RA---_5RA5LC---3LC6RB5RB---_---1RE6RB1LC3RE5LC4LC_4RF2RE4LD4RB3RE5LD4LD_1LF6RC0LC1LE1RA4RB---_---3LF---4RA1RC---2RF
```

BBi 33: $t\ge\sigma>F_{\varphi_\omega(0)}^{[4]}(55)+100$.

[Ordinary proof](families/weighted/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-47263166"></a>

## BBi 34–40

`472631662719aa9fa5539e9b6fed715977cdecce91ff758ceb861bb64a5c3a83`

6 states, 7 symbols, 34 working transitions. Halts on a missing transition.

```text
5RB2RE4LA4RB3RE5LA4LA_5RD5LC---3LC6RB5RB---_2RC1RE6RB1LC3RE5LC4LC_3LA4LA---3LA6RD5RD---_1LF6RC0LC1LE1RD4RB---_---3LF1RC4RD------2RF
```

BBi 34–40: $t\ge\sigma>F_{\varphi_\omega(0)+1}(F_{\varphi_\omega(0)}^{[27]}(55))+100$.

[Ordinary proof](families/weighted/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-dc6049cb"></a>

## BBi 41–47

`dc6049cb9db8064829ebb8382f361b575b649dfafbeeeda75662b0acb91857c4`

7 states, 6 symbols, 41 working transitions. Halts on a missing transition.

```text
2LB1RA1LB3RA0RB---_5RA4RB2RD4RA3LB0RD_5LD5LD5RE3LD4RC5RC_0RE3RG4RC1LD4LD5LD_3LF4LF3LF3LF4RE5RE_0RG2RG4LF1RC4LF5LF_2LA2RG2LD1LG1RE1RC
```

BBi 41–47: $t\ge\sigma>F_{\varphi_\omega(0)+2}(F_{\varphi_{11}(0)}(10^{10}))$.

[Ordinary proof](families/higher/proof.md). No Lean theorem is claimed for this exact transition table.

<a id="machine-6aa1f3e5"></a>

## BBi 48

`6aa1f3e5d43605d10a35e47b2878ecb63084c18738a71ee9baef5e2d375cc587`

7 states, 7 symbols, 48 working transitions. Halts on a missing transition.

```text
5RD3RB2LE1LA1RF1RD1LB_4LG2RB2RC6RG---0RB3RC_6LC5RC5LG4LG6RC1LC6LB_5LE5LE5RF3LE4RD5RD6LE_4RB3RA4RD1LE4LE5LE6RF_3LG4LG3LG3LG4RF5RF6LG_3RC2RA4LG1RD4LG5LG6RA
```

BBi 48: $t\ge\sigma>F_{\varphi_\omega(0)+\omega+1}^{[F_{\varphi_3(0)}(10^{10})]}(10^{10})$.

[Ordinary proof](families/higher/proof.md). No Lean theorem is claimed for this exact transition table.

