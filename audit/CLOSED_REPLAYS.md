# Closed issue replay index

This index associates the 24 closed issues in the [snapshot](github-issues-2026-12-13.json) with local replay records.
All 175 criteria still require individual review for closure. Results apply to the revisions and environments in each record.
Regenerate with `ruby scripts/index_closed_replays.rb`. Use `--check` to detect drift.

| Issue | Criteria pending review | Local evidence |
|---|---|---|
| [#2](https://github.com/stockedge/lean-ruby-transpiler/issues/2) | 2.C1, 2.C2, 2.C3 | [closed-ci-2-4.json](closed-ci-2-4.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json)<br>[closed-toolchains-2-4.json](closed-toolchains-2-4.json) |
| [#4](https://github.com/stockedge/lean-ruby-transpiler/issues/4) | 4.C1, 4.C2, 4.C3, 4.C4 | [closed-ci-2-4.json](closed-ci-2-4.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json)<br>[closed-toolchains-2-4.json](closed-toolchains-2-4.json) |
| [#6](https://github.com/stockedge/lean-ruby-transpiler/issues/6) | 6.C1, 6.C2, 6.C3, 6.C4 | [closed-membership-matcher-6-12.json](closed-membership-matcher-6-12.json)<br>[closed-policy-matcher-6-12.json](closed-policy-matcher-6-12.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#8](https://github.com/stockedge/lean-ruby-transpiler/issues/8) | 8.C1, 8.C2, 8.C3, 8.C4 | [closed-compilers-8-9-11.json](closed-compilers-8-9-11.json)<br>[closed-tests-2218137.json](closed-tests-2218137.json) |
| [#9](https://github.com/stockedge/lean-ruby-transpiler/issues/9) | 9.C1, 9.C2, 9.C3, 9.C4 | [closed-compilers-8-9-11.json](closed-compilers-8-9-11.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#11](https://github.com/stockedge/lean-ruby-transpiler/issues/11) | 11.C1, 11.C2, 11.C3, 11.C4 | [closed-compilers-8-9-11.json](closed-compilers-8-9-11.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#12](https://github.com/stockedge/lean-ruby-transpiler/issues/12) | 12.C1, 12.C2, 12.C3, 12.C4 | [closed-membership-matcher-6-12.json](closed-membership-matcher-6-12.json)<br>[closed-policy-matcher-6-12.json](closed-policy-matcher-6-12.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#14](https://github.com/stockedge/lean-ruby-transpiler/issues/14) | 14.C1, 14.C2, 14.C3, 14.C4 | [closed-effects-observation-14-15.json](closed-effects-observation-14-15.json)<br>[closed-observation-boundaries-14-15.json](closed-observation-boundaries-14-15.json)<br>[closed-rebuild-14-19.json](closed-rebuild-14-19.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#15](https://github.com/stockedge/lean-ruby-transpiler/issues/15) | 15.C1, 15.C2, 15.C3, 15.C4 | [closed-effects-observation-14-15.json](closed-effects-observation-14-15.json)<br>[closed-observation-boundaries-14-15.json](closed-observation-boundaries-14-15.json)<br>[closed-rebuild-14-19.json](closed-rebuild-14-19.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#16](https://github.com/stockedge/lean-ruby-transpiler/issues/16) | 16.C1, 16.C2, 16.C3, 16.C4 | [closed-postgresql-replay-16-18.json](closed-postgresql-replay-16-18.json)<br>[closed-rebuild-14-19.json](closed-rebuild-14-19.json)<br>[closed-refinement-16-18-19.json](closed-refinement-16-18-19.json)<br>[closed-sqlite-parser-16.json](closed-sqlite-parser-16.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#18](https://github.com/stockedge/lean-ruby-transpiler/issues/18) | 18.C1, 18.C2, 18.C3, 18.C4 | [closed-create-binding-18-19.json](closed-create-binding-18-19.json)<br>[closed-postgresql-replay-16-18.json](closed-postgresql-replay-16-18.json)<br>[closed-rebuild-14-19.json](closed-rebuild-14-19.json)<br>[closed-refinement-16-18-19.json](closed-refinement-16-18-19.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#19](https://github.com/stockedge/lean-ruby-transpiler/issues/19) | 19.C1, 19.C2, 19.C3, 19.C4 | [closed-create-binding-18-19.json](closed-create-binding-18-19.json)<br>[closed-rebuild-14-19.json](closed-rebuild-14-19.json)<br>[closed-refinement-16-18-19.json](closed-refinement-16-18-19.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#20](https://github.com/stockedge/lean-ruby-transpiler/issues/20) | 20.C1, 20.C2, 20.C3, 20.C4 | [closed-native-registry-20-21-60.json](closed-native-registry-20-21-60.json)<br>[closed-replay-20-24.json](closed-replay-20-24.json)<br>[closed-tests-a636e63.json](closed-tests-a636e63.json)<br>[closed-tests-d69dd87.json](closed-tests-d69dd87.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#21](https://github.com/stockedge/lean-ruby-transpiler/issues/21) | 21.C1, 21.C2, 21.C3, 21.C4, 21.R1, 21.R2, 21.R3, 21.R4, 21.R5, 21.G1, 21.G2, 21.G3, 21.G4, 21.G5 | [closed-native-registry-20-21-60.json](closed-native-registry-20-21-60.json)<br>[closed-tests-a636e63.json](closed-tests-a636e63.json)<br>[closed-tests-d69dd87.json](closed-tests-d69dd87.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json)<br>[closed-wsl-reexecution-21-60.json](closed-wsl-reexecution-21-60.json)<br>[native-replay-21-60.json](native-replay-21-60.json) |
| [#23](https://github.com/stockedge/lean-ruby-transpiler/issues/23) | 23.C1, 23.C2, 23.C3, 23.C4 | [closed-clean-integration-6dc4142.json](closed-clean-integration-6dc4142.json)<br>[closed-synthesis-23.json](closed-synthesis-23.json)<br>[closed-synthesis-replay-23-25.json](closed-synthesis-replay-23-25.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#24](https://github.com/stockedge/lean-ruby-transpiler/issues/24) | 24.C1, 24.C2, 24.C3, 24.C4 | [closed-clean-integration-6dc4142.json](closed-clean-integration-6dc4142.json)<br>[closed-interventions-24-25.json](closed-interventions-24-25.json)<br>[closed-replay-20-24.json](closed-replay-20-24.json)<br>[closed-synthesis-replay-23-25.json](closed-synthesis-replay-23-25.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#25](https://github.com/stockedge/lean-ruby-transpiler/issues/25) | 25.C1, 25.C2, 25.C3, 25.C4 | [closed-clean-integration-6dc4142.json](closed-clean-integration-6dc4142.json)<br>[closed-interventions-24-25.json](closed-interventions-24-25.json)<br>[closed-synthesis-replay-23-25.json](closed-synthesis-replay-23-25.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#31](https://github.com/stockedge/lean-ruby-transpiler/issues/31) | 31.C1, 31.C2, 31.C3, 31.C4, 31.R1, 31.R2, 31.R3, 31.R4, 31.R5, 31.G1, 31.G2, 31.G3, 31.G4, 31.G5 | [closed-tests-2218137.json](closed-tests-2218137.json)<br>[closed-tests-d69dd87.json](closed-tests-d69dd87.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json)<br>[closed-updr-pbt-31-34.json](closed-updr-pbt-31-34.json)<br>[closed-veil-replay-31.json](closed-veil-replay-31.json) |
| [#34](https://github.com/stockedge/lean-ruby-transpiler/issues/34) | 34.C1, 34.C2, 34.C3, 34.C4, 34.R1, 34.R2, 34.R3, 34.R4, 34.R5, 34.G1, 34.G2, 34.G3, 34.G4, 34.G5 | [closed-pbt-eligibility-34-54-63.json](closed-pbt-eligibility-34-54-63.json)<br>[closed-pbt-timeouts-34-63.json](closed-pbt-timeouts-34-63.json)<br>[closed-tests-10f2cec.json](closed-tests-10f2cec.json)<br>[closed-tests-706c706.json](closed-tests-706c706.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json)<br>[closed-updr-pbt-31-34.json](closed-updr-pbt-31-34.json) |
| [#35](https://github.com/stockedge/lean-ruby-transpiler/issues/35) | 35.C1, 35.C2, 35.C3, 35.C4, 35.R1, 35.R2, 35.R3, 35.R4, 35.R5, 35.G1, 35.G2, 35.G3, 35.G4, 35.G5 | [closed-exception-35-63.json](closed-exception-35-63.json)<br>[closed-stateful-35.json](closed-stateful-35.json)<br>[closed-stateful-domain-35.json](closed-stateful-domain-35.json)<br>[closed-tests-9c821b1.json](closed-tests-9c821b1.json)<br>[closed-tests-d69dd87.json](closed-tests-d69dd87.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#49](https://github.com/stockedge/lean-ruby-transpiler/issues/49) | 49.C1, 49.C2, 49.C3, 49.C4, 49.R1, 49.R2, 49.R3, 49.R4, 49.R5, 49.G1, 49.G2, 49.G3, 49.G4, 49.G5 | [closed-composition-49.json](closed-composition-49.json)<br>[closed-composition-replay-49.json](closed-composition-replay-49.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#54](https://github.com/stockedge/lean-ruby-transpiler/issues/54) | 54.C1, 54.C2, 54.C3, 54.C4, 54.R1, 54.R2, 54.R3, 54.R4, 54.R5, 54.G1, 54.G2, 54.G3, 54.G4, 54.G5 | [closed-pbt-54.json](closed-pbt-54.json)<br>[closed-pbt-eligibility-34-54-63.json](closed-pbt-eligibility-34-54-63.json)<br>[closed-tests-10f2cec.json](closed-tests-10f2cec.json)<br>[closed-tests-706c706.json](closed-tests-706c706.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |
| [#60](https://github.com/stockedge/lean-ruby-transpiler/issues/60) | 60.C1, 60.C2, 60.C3, 60.C4, 60.R1, 60.R2, 60.R3, 60.R4, 60.R5, 60.G1, 60.G2, 60.G3, 60.G4, 60.G5 | [closed-native-registry-20-21-60.json](closed-native-registry-20-21-60.json)<br>[closed-tests-a636e63.json](closed-tests-a636e63.json)<br>[closed-tests-d69dd87.json](closed-tests-d69dd87.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json)<br>[closed-wsl-reexecution-21-60.json](closed-wsl-reexecution-21-60.json)<br>[native-replay-21-60.json](native-replay-21-60.json) |
| [#63](https://github.com/stockedge/lean-ruby-transpiler/issues/63) | 63.C1, 63.C2, 63.C3, 63.C4, 63.R1, 63.R2, 63.R3, 63.R4, 63.R5, 63.G1, 63.G2, 63.G3, 63.G4, 63.G5 | [closed-exception-35-63.json](closed-exception-35-63.json)<br>[closed-pbt-eligibility-34-54-63.json](closed-pbt-eligibility-34-54-63.json)<br>[closed-pbt-timeouts-34-63.json](closed-pbt-timeouts-34-63.json)<br>[closed-shrink-63.json](closed-shrink-63.json)<br>[closed-tests-10f2cec.json](closed-tests-10f2cec.json)<br>[closed-tests-706c706.json](closed-tests-706c706.json)<br>[closed-tests-9c821b1.json](closed-tests-9c821b1.json)<br>[closed-tests-d69dd87.json](closed-tests-d69dd87.json)<br>[closed-tests-db8091c.json](closed-tests-db8091c.json) |

## Record digests

SHA-256 uses LF line endings.

- `ff374d04bf20144dcf497a2463ae48da99c419469acef8f2d1a450ed43d93718`  closed-ci-2-4.json
- `cc79cbcd337f1a656b6c57b4ed8880b666594207b6cddb618b7bdd28f03d7763`  closed-clean-integration-6dc4142.json
- `dd3c405a8b938a3191f0048445390116346bc1470b7467a925ed1d8bb2ac44dc`  closed-compilers-8-9-11.json
- `f7ba8c76f2cedd7a692d998a820386655a319b3e21587739d43628ba5867bcf3`  closed-composition-49.json
- `de17d5154d277f03294357f3d474acfd9345a86ec093fa151da374b9b19b1bad`  closed-composition-replay-49.json
- `916980530f6c0d19404e7d40c93083ab7d5a1df2ee3a331fd937c001088abe7f`  closed-create-binding-18-19.json
- `53b0c778577f4dc93f7ab831ab269a27268ea7a84820cee5dd1f1c720cd23e21`  closed-effects-observation-14-15.json
- `c1a41ce4086e972610fb5c654d4fb58c8f44ec6f83249c3ef3e8e1c2e06b1a83`  closed-exception-35-63.json
- `3b093e63e503cae8e3130d53eb29091a7ce54cbf6300ed8aeec4ad949b4d4e7a`  closed-interventions-24-25.json
- `5117b8f00518c2d66c2082fd4b3052827cfe2e498912165181677203213b71ac`  closed-membership-matcher-6-12.json
- `732fca7d7a92759520589f115c12b2c7da06ef0f9c956395dfdebf2ec6d60a18`  closed-native-registry-20-21-60.json
- `33ac58fbb34fcba90df1520349700915ec1904cc0b6ca7dba4df927f5643bdc3`  closed-observation-boundaries-14-15.json
- `6eff12333e0b661642f600c53fc3a1b730a2ed71e7bc64b7151008b64900ccf9`  closed-pbt-54.json
- `179682e15766426169650237f18654b7277c9f60b5455a900d039b7439a5922f`  closed-pbt-eligibility-34-54-63.json
- `b9f18fe5ce41150e227da7b3b83d56271ef5dabbae5d74e1ccba5304623d9cef`  closed-pbt-timeouts-34-63.json
- `fbde754fbe6465ead057ee5dc8ab8a10eba708dd0c9f1c69b113050ea1a61b00`  closed-policy-matcher-6-12.json
- `34c55397be1d81795a0f50710521ec2587354724bbc607758b5b171722740099`  closed-postgresql-replay-16-18.json
- `25a5a0d7d5bdf5170dd0d411736e6f1be721c56b9c05683ac862644e159bafed`  closed-rebuild-14-19.json
- `985b67589fbc96727bb5bd017509936134dc963259fc5fb622d0e686d3583e7a`  closed-refinement-16-18-19.json
- `b89611bffd75d2658153ea598a1d1774c840f7d21a5b9b3529b61ebb6d0df5a8`  closed-replay-20-24.json
- `43f197ecafd8e7465c30ea26954aa036128aa8cbebb69cd278cf99a7a73fe8fb`  closed-shrink-63.json
- `d3ca4b7f1edfe9c0825205372dfdf63f1f1f6f7dd89ca6e71d0c82d2ed1b84b9`  closed-sqlite-parser-16.json
- `568ae1a31d41b1724f3115f31b1094501fbff2568fe65318d605b545219b5dcd`  closed-stateful-35.json
- `c281d2b752df33ab23ab6080202c77fddc95c1eb4debce84d6fcdab6dd348160`  closed-stateful-domain-35.json
- `e65d53dfeef18cd174573ead9014fed6724f9e69b848bbc05209248ec595fa24`  closed-synthesis-23.json
- `952ed230a985901a381cccbe61ccdc3d40529a2b7469cf7dd6ff620430a67106`  closed-synthesis-replay-23-25.json
- `db189a750298b9815115bfc684fe34cc4b169e9e8dfdd3bfa3846f066bc58d10`  closed-tests-10f2cec.json
- `4751d63cadea4b4cae146c59ad15c1bd7f01a0e0c8c0dee2542d0e7343c7bb28`  closed-tests-2218137.json
- `8c82883daf02e52a39526a0f80df2c8c51c10cf7eaa9fa3f16deddb1e83cfd84`  closed-tests-706c706.json
- `6ed34172a4e94e801a2dbd1ed10e25a346aa9471e1c043951f8b1879af7cbf9a`  closed-tests-9c821b1.json
- `61d06af96bc6885c0f96c7547403b15427afeb26f16a52a307ba379de406f279`  closed-tests-a636e63.json
- `d265cc3031561c4eeb56c4d40ef935be7d12bbcd45762b5bfa53621d4d4217a6`  closed-tests-d69dd87.json
- `4ad04ccd54c1ec75d3e605441a07227d806ef9321157c2ee849280366b952ec1`  closed-tests-db8091c.json
- `1bd9d82c6566879f334fe7c735fad971384e9d5ce78366781392e7c0170f47b5`  closed-toolchains-2-4.json
- `8e08ffd4232222a852a94251a24c99f5e55819f0d5101b8c81d54c48d6fc1916`  closed-updr-pbt-31-34.json
- `66e2aa2515291d81e7e9a7d0049ba83695afeb758a3d5b143da3e33d8cd854cb`  closed-veil-replay-31.json
- `24ed93e2d947ec96b3fc6b7ddcdb77928c27a4a6ec0541c30d3b3d51b41364a2`  closed-wsl-reexecution-21-60.json
- `57f5573f0b3415fa402d72e985746bc41357475c66af9086a8677e4cf03207ef`  native-replay-21-60.json
